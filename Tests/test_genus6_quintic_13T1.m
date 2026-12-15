// Genus 6, a SMOOTH PLANE QUINTIC: the Klein quintic, end to end.
// Doc/SPEC-genus5plus.md §9 (the degree-13 controls).
//
// Degree 13, the CYCLIC cover, shift class (1,3,9): monodromy C13.  The
// curve is y^13 = x(1 - x)^3, which is the Klein quintic
// x^4 y + y^4 z + z^4 x = 0: the automorphism (x, y, z) -> (zeta x,
// zeta^9 y, zeta^3 z) of order 13 has the three coordinate points as fixed
// points, and the quotient is P^1 branched at three points (spec §9).  Its
// canonical ideal needs 6 quadrics (cutting the Veronese surface) and 3
// cubics, the same counts as a trigonal curve, so the verdict is
// "Exceptional" (spec §1); test_genus6_trig_13T1.m is the trigonal twin.
//
// Defined over Q (S_3-related members), so DegreeBound := 1.  Aut contains
// C13 fixing P, so the rescaler's no-weight-zero fallback applies here too
// (Doc/adr-rescaling-factor.md).
//
// THE ANSWER: X : y^13 = x(1 - x)^3 over Q, genus 6, phi = x; plane model
// x^4 y + y^4 z + z^4 x = 0, nonsingular of genus 6.
//
// prec:=<n> on the command line overrides the default (server measurement).

AttachSpec("Code/spec");
prec := assigned prec select StringToInteger(prec) else 30;   // lowest prec tried that passes (server, 2026-12-14)

S13 := Sym(13);
s := S13!(1,2,3,4,5,6,7,8,9,10,11,12,13);
sigma := [s, s^3, s^9];

assert &*Reverse(sigma) eq Id(S13);
Gamma := TriangleSubgroup(sigma);
assert Genus(Gamma) eq 6;

cbin := GetEnv("POWSER_ARNOLDI_BIN");
if cbin eq "" then cbin := "powser_arnoldi"; end if;
retc := System(Sprintf("command -v %o > /dev/null 2>&1 || test -x %o", cbin, cbin));
powseral := (retc eq 0) select "CArnoldi" else "Arnoldi";
printf "PowserAl := %o, prec := %o\n", powseral, prec;

t0 := Cputime();
X, phi, Gamma := BelyiMap(Gamma : prec := prec, DegreeBound := 1, PowserAl := powseral);
printf "BelyiMap took %o s\n", Cputime(t0);
printf "X = %o\nphi = %o\n", X, phi;

assert not Gamma`TriangleIsHyperelliptic;
assert Gamma`TrianglePetriCase eq "Exceptional";
assert Gamma`TriangleCanonicalGeneratorDegrees eq [2, 2, 2, 2, 2, 2, 3, 3, 3];
assert Gamma`TriangleFormDegree eq 3;
assert Genus(X) eq 6;
assert Degree(BaseRing(X)) eq 1;
assert Degree(phi) eq 13;
assert BelyiMapSanityCheck(sigma, X, phi);

// the closed form, verified on its own
A2<xa, ya> := AffineSpace(Rationals(), 2);
Xc := Curve(A2, ya^13 - xa*(1 - xa)^3);
phic := FunctionField(Xc)!xa;
assert Genus(Xc) eq 6;
assert Degree(phic) eq 13;
assert BelyiMapSanityCheck(sigma, Xc, phic);

// and the plane quintic it is
P2<xq, yq, zq> := ProjectiveSpace(Rationals(), 2);
Kq := Curve(P2, xq^4*yq + yq^4*zq + zq^4*xq);
assert IsNonsingular(Kq);
assert Genus(Kq) eq 6;

print "ALL TESTS PASSED";
quit;
