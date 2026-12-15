// ================================================================================
// Belyi maps in genus g >= 5, not hyperelliptic: the canonical model in P^(g-1)
// ================================================================================
//
// The curve comes from petri.m: TrianglePetriTest returns the RREF quadrics
// of I_2 and, in the exceptional cases (trigonal; plane quintic at g = 6),
// the g-3 cubics.  Those rows ARE the numerical equations of the canonical
// curve, indexed by CanonicalMonomials(g, 2) and (g, 3) with affine weights.
//
// The map is phi = -A/B with A, B forms of the least degree d such that
// (2g-2)d - N > 2g-2, so that H^0(dK - phi^*(oo)) is nonspecial of
// dimension (2g-2)d - N - g + 1 (the "honest" dimension).  Riemann-Hurwitz
// gives N >= 2g+1, so d >= 3.  The pair is the kernel of A + phi*B = 0 with
// B's vanishing order at P TUNED until the kernel, reduced modulo I_d, is
// one-dimensional -- the genus-3/4 construction, unchanged.
//
// Differences from genus4.m, all from Doc/SPEC-genus5plus.md:
//   - rows are HOMOGENEOUS products f^m f_g^(d-|m|), never x^m (§3 step 0,
//     §4; Doc/adr-series-stage-echelonization.md §4).  Vanishing conditions
//     at P are unchanged, since f_g^d has a nonzero leading coefficient;
//     the weights handed to the rescaler stay affine;
//   - I_d is built from the stored generators, S_(d-2) I_2 + S_(d-3) cubics,
//     and its dimension is a hard check of the Petri verdict (§4);
//   - the first quadric sets lambda with the map; every other row gets the
//     same lambda and its own pivot (§5);
//   - the curve is described to TriangleMakeBelyiMap by
//     TriangleCanonicalGeneratorDegrees, not by a genus-specific flag (§5a).

import "serieskernel.m" : SeriesZeroify, SeriesRREF, SeriesColumnsAvailable,
    SeriesKernel, SeriesConditionNullSpace, SeriesReduceModRREF, SeriesLastNonzero,
    SeriesNormalizedForms;

intrinsic TriangleGenusGeneralNumericalCoefficients(Sk::SeqEnum, Gamma::GrpPSL2Tri :
    quadrics := [], cubics := [], vals2 := [], vals3 := [],
    Representative := "Tuned", Pivot := "Centred") -> Any
  {Numerical curve, numerator and denominator coefficients for a
   non-hyperelliptic Belyi map of genus g >= 5; assigns them to Gamma.

   Input: Sk, an echelonized basis of S_2(Gamma) from PowerSeriesBasis;
          Gamma, a triangle subgroup of genus >= 5, not hyperelliptic;
          quadrics, cubics, vals2, vals3, optionally, as returned by
          TrianglePetriTest, to avoid recomputing them.
   Output: Gamma, followed by curve_coeffs, lc, num_coeffs, denom_coeffs,
           curve_vals, num_vals, denom_vals, as in
           TriangleGenus4NumericalCoefficients.  The curve list is the
           quadric rows followed by the cubic rows; their degrees are
           assigned to Gamma`TriangleCanonicalGeneratorDegrees.  A and B are
           indexed by CanonicalMonomials(g, d), d in Gamma`TriangleFormDegree.

   Representative and Pivot mean what they mean in
   TriangleGenus4NumericalCoefficients: "Tuned" or "RREFRow" for the
   representative of (A, B); "Centred" or "LastNonzero" for the
   normalizing pivot of each row.}

  require Representative in ["Tuned", "RREFRow"] :
      "Representative should be \"Tuned\" or \"RREFRow\"";
  require Pivot in ["Centred", "LastNonzero"] :
      "Pivot should be \"Centred\" or \"LastNonzero\"";

  gg := Genus(Gamma);   // NOT `g`: a ring generator named g would rebind it
  require gg ge 5 :
      "TriangleGenusGeneralNumericalCoefficients is for genus >= 5 (genus 4 is genus4.m, genus 3 is genus3nonhyperelliptic.m)";
  require #Sk eq gg :
      Sprintf("Sk should be an echelonized basis of S_2(Gamma), which has dimension %o in genus %o; got %o forms", gg, gg, #Sk);

  prec := Precision(BaseRing(Parent(Sk[1][1])));
  eps := 10^(-prec/2);   // rational exponent -> FldReElt, as NumericalKernel wants
  CC := BaseRing(Parent(Sk[1][1]));
  if not assigned Gamma`TriangleNumericalPrecision then
    Gamma`TriangleNumericalPrecision := prec;
  end if;

  // ------------------------------------------------------------------
  // 1. the curve, from the Petri stage
  // ------------------------------------------------------------------
  if #quadrics eq 0 then
    _, quadrics, cubics, vals2, vals3 := TrianglePetriTest(Sk, Gamma);
  end if;
  petri_case := Gamma`TrianglePetriCase;
  mons2 := CanonicalMonomials(gg, 2);
  mons3 := CanonicalMonomials(gg, 3);
  error if #quadrics ne CanonicalIdealDimension(gg, 2),
      Sprintf("expected %o quadrics, got %o", CanonicalIdealDimension(gg, 2), #quadrics);
  error if #cubics notin {0, gg - 3},
      Sprintf("expected 0 or %o cubics, got %o", gg - 3, #cubics);
  error if #vals2 ne #mons2 or (#cubics gt 0 and #vals3 ne #mons3),
      "vals2 and vals3 should be the weights TrianglePetriTest returns";

  Delta := ContainingTriangleGroup(Gamma);
  phipser, kappa := TrianglePhi(Delta);
  fs := SeriesNormalizedForms(Sk, kappa, eps);
  svals := [Valuation(f) : f in fs];
  require #Set(svals) eq gg and svals eq Sort(svals) :
      Sprintf("the echelonized basis is numerically degenerate at prec %o: the forms vanish to orders %o at the expansion point, which should be strictly increasing; raise prec", prec, svals);

  // ------------------------------------------------------------------
  // 2. the shape of the problem
  // ------------------------------------------------------------------
  sigma := DefiningPermutation(Gamma);
  N := Degree(Parent(sigma[1]));
  dK := 2*gg - 2;
  d := 1;
  while dK*d - N le dK do
    d +:= 1;
  end while;
  dimI := CanonicalIdealDimension(gg, d);
  honest := dK*d - N - gg + 1;

  aa := DefiningABC(Gamma)[1];
  s := #CycleDecomposition(sigma[1])[1];
  e := aa div s;
  error if e*s ne aa,
      Sprintf("the ramification index %o at the expansion point does not divide a = %o", s, aa);
  vphi := Valuation(phipser);
  error if vphi ne aa,
      Sprintf("ord_w(phi) = %o, expected a = %o; the expansion is not centred where phi vanishes", vphi, aa);

  vprintf Shimura : "Computing Belyi map: genus %o, Petri case %o, deg phi = %o, ord_P(phi) = %o, forms of degree %o, dim I_%o = %o, honest dimension %o, stride %o\n",
      gg, petri_case, N, s, d, d, dimI, honest, e;

  // ------------------------------------------------------------------
  // 3. I_d from the stored generators: S_(d-2) I_2 + S_(d-3) cubics
  // ------------------------------------------------------------------
  vprintf Shimura : "\tForming the reduction basis of I_%o from %o quadrics and %o cubics...\n", d, #quadrics, #cubics;
  mons := CanonicalMonomials(gg, d);
  nd := #mons;
  R := PolynomialRing(CC, gg - 1);
  Mon := func<m | &*[R.i^(m[i]) : i in [1..gg-1]]>;
  gens := [<&+[q[i]*Mon(mons2[i]) : i in [1..#mons2]], 2> : q in quadrics]
      cat [<&+[c[i]*Mon(mons3[i]) : i in [1..#mons3]], 3> : c in cubics];
  Irows := [];
  for G in gens do
    for m in CanonicalMonomials(gg, d - G[2]) do
      Append(~Irows, [MonomialCoefficient(Mon(m)*G[1], Mon(mm)) : mm in mons]);
    end for;
  end for;
  isc := Max([Max([Abs(c) : c in r]) : r in Irows]);
  Ibas, Ipiv := SeriesRREF(Irows, isc*10^(-(prec div 2)));
  vprintf Shimura : "\tI_%o: %o products of generators, rank %o (expected %o)\n", d, #Irows, #Ibas, dimI;
  error if #Ibas ne dimI,
      Sprintf("the generators span %o dimensions of I_%o, expected %o: the Petri verdict %o is inconsistent with the degree-%o ideal; raise prec",
              #Ibas, d, dimI, petri_case, d);

  // ------------------------------------------------------------------
  // 4. the degree-d monomial series, and phi times each of them
  // ------------------------------------------------------------------
  serd := [&*[fs[i]^(m[i]) : i in [1..gg-1]]*fs[gg]^(d - &+m) : m in mons];
  hvals := [Valuation(h) : h in serd];
  assert hvals eq [&+[m[i]*svals[i] : i in [1..gg-1]] + (d - &+m)*svals[gg] : m in mons];
  minval := Min(hvals);
  error if exists{v : v in hvals | (v - minval) mod e ne 0},
      "the monomial valuations are not congruent mod the stabilizer order";
  map_vals := [v - d*svals[gg] : v in hvals];   // affine weights, for the rescaler
  phiCC := Parent(serd[1])!phipser;
  phiserd := [h*phiCC : h in serd];

  // ------------------------------------------------------------------
  // 5. the joint system, with the vanishing order at P tuned so that the
  //    solution space is exactly 1-dimensional
  // ------------------------------------------------------------------
  navailJ := SeriesColumnsAvailable(serd cat phiserd, minval, e);
  ncolsJ := Min(navailJ, Max(6*nd, 2*nd + 20));
  vprintf Shimura : "\tForming matrix of monomials of degree %o (%o monomials, %o rows, %o columns of %o available)...\n",
      d, nd, 2*nd, ncolsJ, navailJ;
  error if ncolsJ lt 2*nd + 5,
      Sprintf("not enough terms in the power series basis for the joint system: %o strided columns available, %o needed, %o wanted; raise prec",
              navailJ, 2*nd + 5, Max(6*nd, 2*nd + 20));

  tuned := Representative eq "Tuned";
  jvan := tuned select Max(0, honest - 1) else 0;
  Bvec := [CC | ];
  Avec := [CC | ];
  found := false;
  tries := 0;
  nc := 0;
  while not found do
    tries +:= 1;
    error if tries gt 6*d + 6,
        Sprintf("the vanishing order at P did not settle on a 1-dimensional solution space after %o tries; raise prec", tries);

    if jvan eq 0 then
      Wbas := [[CC | (m eq k select 1 else 0) : m in [1..nd]] : k in [1..nd]];
    else
      cons := [[Coefficient(serd[m], minval + e*k) : m in [1..nd]] : k in [0..jvan-1]];
      Wbas := SeriesConditionNullSpace(cons, nd, CC, prec);
    end if;
    error if #Wbas eq 0,
        Sprintf("no degree-%o form vanishes to order %o at P; raise prec", d, jvan);

    // phi*B first, then A, so the relation reads phi*B + A = 0
    Wphi := [&+[Wbas[k][m]*phiserd[m] : m in [1..nd]] : k in [1..#Wbas]];
    rows := Wphi cat serd;
    nc := Min(ncolsJ, SeriesColumnsAvailable(rows, minval, e));
    error if nc lt #rows + 5,
        Sprintf("not enough terms for the joint system at vanishing order %o: %o strided columns, %o rows; raise prec",
                jvan, nc, #rows);
    ker := SeriesKernel(rows, minval, e, nc, eps, CC);

    // back to monomial coordinates, both halves reduced modulo I_d
    red := [];
    for v0 in ker do
      mv := Max([Abs(c) : c in v0]);
      if mv eq 0 then
        continue;
      end if;
      v := [c/mv : c in v0];
      Bm := [&+[v[k]*Wbas[k][m] : k in [1..#Wbas]] : m in [1..nd]];
      Am := [v[#Wbas + m] : m in [1..nd]];
      Append(~red, SeriesReduceModRREF(Bm, Ibas, Ipiv) cat SeriesReduceModRREF(Am, Ibas, Ipiv));
    end for;

    hrows := [];
    if #red gt 0 then
      rsc := Max([Max([Abs(c) : c in u]) : u in red]);
      if rsc gt 10^(-(prec div 3)) then
        hrows := SeriesRREF(red, rsc*10^(-(prec div 2)));
      end if;
    end if;

    vprintf Shimura : "\tvanishing order %o at P: solution space has dimension %o\n", jvan, #hrows;
    if not tuned then
      error if #hrows eq 0, "no (A,B) with phi = -A/B was found; raise prec";
      for r in hrows do
        if Max([Abs(r[m]) : m in [1..nd]]) gt 10^(-(prec div 3)) then
          found := true;
          Bvec := [r[m] : m in [1..nd]];
          Avec := [r[nd+m] : m in [1..nd]];
          break;
        end if;
      end for;
      error if not found, "every RREF row has a vanishing B-part; raise prec";
      vprintf Shimura : "\tRREF row taken from a %o-dimensional solution space\n", #hrows;
    elif #hrows eq 1 then
      found := true;
      Bvec := [hrows[1][m] : m in [1..nd]];
      Avec := [hrows[1][nd+m] : m in [1..nd]];
    elif #hrows eq 0 then
      error if jvan eq 0,
          "no (A,B) with phi = -A/B was found even with no vanishing imposed at P; raise prec";
      jvan -:= 1;
    else
      jvan +:= 1;
    end if;
  end while;

  // ------------------------------------------------------------------
  // 6. the correctness check: phi = -A/B to full precision (in-sample, as
  //    in genus4.m)
  // ------------------------------------------------------------------
  resnum := RealField(prec)!0;
  resden := RealField(prec)!0;
  for k in [0..nc-1] do
    n := minval + e*k;
    tot := &+[Bvec[m]*Coefficient(phiserd[m], n) : m in [1..nd]]
         + &+[Avec[m]*Coefficient(serd[m], n) : m in [1..nd]];
    sc := &+[Abs(Bvec[m]*Coefficient(phiserd[m], n)) : m in [1..nd]]
        + &+[Abs(Avec[m]*Coefficient(serd[m], n)) : m in [1..nd]];
    resnum := Max(resnum, Abs(tot));
    resden := Max(resden, sc);
  end for;
  error if resden eq 0, "the joint system is numerically zero; raise prec";
  relres := resnum/resden;
  vprintf Shimura : "\tphi = -A/B holds to relative residual %o\n", RealField(6)!relres;
  error if relres gt 10^(-(prec div 3)),
      Sprintf("phi = -A/B holds only to relative residual %o; raise prec, or check that the expansion is centred where phi vanishes",
              RealField(6)!relres);

  num_coeffs := SeriesZeroify(Avec, prec);
  denom_coeffs := SeriesZeroify(Bvec, prec);
  num_vals := map_vals;
  denom_vals := map_vals;

  // ------------------------------------------------------------------
  // 7. undo the torus.  lambda comes from the map; the rescaler sees the
  //    first quadric as the curve, every other row is rescaled by the
  //    same lambda and normalized by its own pivot here
  // ------------------------------------------------------------------
  if Pivot eq "Centred" then
    rinds := "Centred";
  else
    rinds := [SeriesLastNonzero(quadrics[1]), SeriesLastNonzero(num_coeffs), SeriesLastNonzero(denom_coeffs)];
    error if 0 in rinds, "the first quadric, A or B is numerically zero; raise prec";
  end if;
  rest := [<r, vals2> : r in quadrics[2..#quadrics]] cat [<r, vals3> : r in cubics];
  // rest is consulted for lambda only when A, B lack a weight-zero term (§9)
  lambda, q1, lc, num_coeffs, denom_coeffs :=
      TriangleRescaleCoefficients(Gamma, [quadrics[1], num_coeffs, denom_coeffs],
                                         [vals2, num_vals, denom_vals] :
                                  rescale_ind := rinds, extra_curve := rest);
  curve_rows := [q1];
  pivs := [];
  for rv in rest do
    row := SeriesZeroify([rv[1][i]*lambda^(rv[2][i]) : i in [1..#rv[1]]], prec);
    ind := Pivot eq "Centred" select CentralPivot(row, rv[2], prec) else SeriesLastNonzero(row);
    error if ind lt 1, "a curve generator is numerically zero after rescaling; raise prec";
    Append(~pivs, ind);
    Append(~curve_rows, [c/row[ind] : c in row]);
  end for;
  vprintf Shimura : "\trescaling %o quadrics and %o cubics by lambda; rows after the first normalized at monomial indices %o\n",
      #quadrics, #cubics, pivs;
  curve_coeffs := &cat curve_rows;
  curve_vals := &cat([vals2 : q in quadrics] cat [vals3 : c in cubics]);

  // ------------------------------------------------------------------
  // 8. write numerical attributes
  // ------------------------------------------------------------------
  Gamma`TriangleNumericalCurveCoefficients := curve_coeffs;
  Gamma`TriangleNumericalBelyiMapLeadingCoefficient := lc;
  Gamma`TriangleNumericalBelyiMapNumeratorCoefficients := num_coeffs;
  Gamma`TriangleNumericalBelyiMapDenominatorCoefficients := denom_coeffs;
  Gamma`TriangleRescalingFactor := lambda;
  Gamma`TriangleFormDegree := d;
  Gamma`TriangleCanonicalGeneratorDegrees := [2 : q in quadrics] cat [3 : c in cubics];
  vprintf Shimura : "...Belyi map found!\n";
  return Gamma, curve_coeffs, lc, num_coeffs, denom_coeffs, curve_vals, num_vals, denom_vals;
end intrinsic;
