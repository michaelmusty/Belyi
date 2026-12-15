# ADR: the rescaling factor when the map has no weight-zero coefficient

*Decision record for a change to `TriangleRescaleCoefficients`
(`Code/recognition.m`), made 2026-12-14 during Stage 1 of
`Doc/SPEC-genus5plus.md`, where the genus-5 trigonal test
(`Tests/test_genus5_trig_11T1.m`) could not get past the rescaling step.
Spec §9 had listed the underlying limitation as an inherited debt, "not yet
hit".*

## 1. Setup and notation

**Forms and weights.**  `PowerSeriesBasis` returns an echelonized basis
`f_1, ..., f_g` of `S_2(Gamma)`, expanded in a local coordinate `w` at the
expansion point `P`, with orders of vanishing `s_1 < s_2 < ... < s_g` at `P`
and leading coefficient 1.  These are the homogeneous coordinates of the
canonical model in `P^(g-1)` (the hyperelliptic path uses its own
coordinates, but the bookkeeping is identical).

A degree-`d` monomial `X^e = X_1^(e_1) ... X_g^(e_g)` has PROJECTIVE weight
`sum_i e_i s_i`.  The rescaler is handed AFFINE weights, on the patch
`X_g != 0` with `x_i = X_i/X_g`: the projective weight minus `d s_g`.  The
monomial `X_g^d`, the constant term affinely, is the unique one of affine
weight 0.  (Why affine: `Code/genus3nonhyperelliptic.m`, "THE TORUS".)

**The torus.**  The basis is fixed by its echelon normalization except for
the choice of local coordinate: `w -> mu w`, with `mu` in `C^x`, multiplies
`X_i` by `mu^(s_i)` and so multiplies the coefficient of a monomial of
weight `w_m` by a power `mu^(w_m)` (affine and projective conventions
differ by a per-degree shift, which the per-equation scalars below absorb).
The numerical expansion is taken in some analytic coordinate; a model over
the field of definition `K` is taken in some algebraic one.  They differ by
an unknown `mu`, which is what the rescaler has to undo.

**Equations and their scalars.**  Call an EQUATION a list of coefficients
`(c_m)` of one polynomial relation, defined only up to an overall scalar:

- each curve generator (the hyperelliptic relation; the plane quartic; the
  genus-4 quadric, and its cubic; each genus-5 quadric and cubic), and
- the MAP: the coefficients of `A` and `B` together, since only
  `phi = -A/B` is determined, so `A` and `B` share one scalar.

For an equation `E` with exact `K`-rational coefficients `a_m` (in some
`K`-rational normalization),

    c_m  =  nu_E * a_m * mu^(w_m),

with `nu_E` in `C^x` unknown and different for different equations.

**What the rescaler must produce.**  A number `lambda` such that, after
multiplying every coefficient by `lambda^(w_m)` and dividing each equation
by one of its own coefficients `c_p` (its pivot), everything lies in `K`:

    c_m lambda^(w_m) / (c_p lambda^(w_p))  =  (a_m/a_p) * (mu lambda)^(w_m - w_p).

So with `G` the gcd of all the weight DIFFERENCES `w_m - w_p` occurring in
the equations that get normalized, it is necessary and sufficient that
`(mu lambda)^G` lie in `K`.  The overall scalars `nu_E` cancel in these
ratios; `lambda` itself must not depend on them.  (`lc`, the leading
coefficient of the map, is a ratio of two coefficients of the same
equation, so it is covered.)

## 2. What the old code did

On the coefficients `c_i` of the MAP alone (numerator then denominator),
keeping the nonzero ones, with affine weights `w_i`:

1. `G0, k := Xgcd([w_i])`, so `sum_i k_i w_i = G0`: the gcd of the RAW
   weights, not of their differences.
2. `Lambda := prod_i c_i^(k_i) = nu^(sum k_i) * (prod a_i^(k_i)) * mu^(G0)`.
3. If `sum k_i != 0`, `nu` survives in `Lambda`; it is removed by
   multiplying by `c_0^(-sum k_i)`, `c_0 = nu a_0` the coefficient of
   weight 0.  If there is no nonzero weight-0 coefficient, ERROR:
   "Unable to create rescaling factor!".  (When `sum k_i = 0`, `nu`
   cancels by itself; the code notes that no existing test reaches the
   weight-0 correction.)
4. `lambda := Lambda^(-1/G0)`, so `mu lambda` is `K`-rational up to a
   `G0`-th root of unity, and the curve is rescaled by this `lambda`.

Two decisions are built into this and were deliberate:

- **One equation only.**  With a single unknown scalar, one weight-0
  coefficient can cancel it.  Put coefficients of TWO equations into the
  product of step 2 and it contains `nu_1^(...) nu_2^(...)`, which no single
  weight-0 coefficient removes: `lambda` picks up a transcendental factor
  and recognition fails.
- **The map, not the curve.**  The map's weights are usually consecutive
  (`G0 = 1`); a curve's need not be.  The KMSV plane quartic of genus 3 is
  even in its second coordinate, so all its weights are even: `lambda` read
  from it is known only up to sign, and the map's odd-weight coefficients
  then need a square root and leave `K`.

## 3. The example that broke it

`11T1`, shift class `(1,2,8)`: `sigma = [s, s^2, s^8]`, `s` an 11-cycle.
The curve is `y^11 = x(1-x)^2`, genus 5, TRIGONAL (`y` has a single pole, of
order 3), with `phi = x`, defined over `Q`.  Its automorphism group is
`C11`, and the generator fixes `P`.

Measured at prec 30 (`Code/petri.m`, `Code/genus-general.m`):

- orders of vanishing `[0, 1, 2, 5, 6]` (`P` is a Weierstrass point), so
  the affine weights of `x_1..x_4` are `-6, -5, -4, -1`;
- Petri "Trigonal": 3 quadrics and 2 cubics; `A` and `B` cubics (`d = 3`).

Nonzero coefficients, by monomial (homogeneous form) and affine weight:

| equation | monomials | weights |
|---|---|---|
| `A` | `X_3^2 X_5`, `X_1 X_4^2` | -8, -8 |
| `B` | `X_1 X_4^2` | -8 |
| quadric 1 | `X_1 X_5`, `X_2 X_4` | -6, -6 |
| quadric 2 | `X_2 X_5`, `X_3 X_4` | -5, -5 |
| quadric 3 | `X_1 X_3`, `X_2^2` | -10, -10 |
| cubic 1 | `X_4 X_5^2`, `X_1 X_2 X_4`, `X_3^3` | -1, -12, -12 |
| cubic 2 | `X_4^2 X_5`, `X_1^2 X_4`, `X_2 X_3^2` | -2, -13, -13 |

**Why the old code failed.**  Step 1 saw the map's weights `[-8, -8, -8]`
and returned `G0 = 8`, `k = (-1, 0, 0)` (hence a "weight gcd is 8" warning,
which reflects only that the weights coincide).  `sum k_i = -1 != 0`, and
there is no coefficient of weight 0, so step 3 errors.

**Why no weight-0 coefficient, and why single weights.**  The automorphism
`rho` fixes `P` and acts on `w` by a primitive 11th root of unity `zeta`: it
is the torus element `mu = zeta`.  It preserves the canonical ideal, so by
uniqueness of the RREF every generator's weights are congruent mod 11; and
`phi o rho = phi`, so the one-dimensional solution space `(A, B)` is
preserved too, and `A` and `B` have weights congruent mod 11.  Here that
class is `-8 = 3 mod 11`, which does not contain 0, so `X_5^3` cannot appear.
In the weight range of degree 3, `[-18, 0]`, the class of 3 contains only
`-8`: `A` and `B` are each of a SINGLE weight, and the map carries no
information about `mu` at all (the torus scales `A` and `B` alike and
cancels in `-A/B`).  The same holds for every quadric.  Only the two cubics
have weight differences, both 11.

So the failure is not specific to this curve: it is what happens whenever
an automorphism fixes `P` and the map's weight class mod its order is not 0.

## 4. The fix

Where the old code raised the error (`sum k_i != 0` and no nonzero weight-0
coefficient), the rescaler now computes `lambda` from RATIOS WITHIN EACH
EQUATION, over weight differences pooled across all equations:

1. For each equation `E` (the map; `curve_coeffs`; each entry of the new
   optional argument `extra_curve`), take its nonzero coefficients, its
   largest one `c_p` as pivot, and for every `m` with `w_m != w_p` the ratio
   `r_m = c_m / c_p = (a_m/a_p) mu^(w_m - w_p)`, of weight difference
   `delta_m = w_m - w_p`.  The scalar `nu_E` has cancelled.
2. `G, k := Xgcd([delta_m])` over all equations, so `sum k_m delta_m = G`.
3. `Lambda := prod r_m^(k_m) = alpha * mu^G`, with `alpha` in `K`.
4. `lambda := Lambda^(-1/G)`, so `mu lambda = alpha^(-1/G) zeta'` for a
   `G`-th root of unity `zeta'`.

Then `(mu lambda)^G = alpha^(-1)` lies in `K`, and since `G` is the gcd of
every difference that any equation is normalized over, each normalized
coefficient `(a_m/a_p) (mu lambda)^(w_m - w_p)` lies in `K`.  This is §1's
criterion, met exactly.

Neither of the old code's dangers comes back:

- ratios are taken only within one equation, so each `nu_E` cancels and
  equations can be mixed freely;
- `G` is the gcd of the UNION of all differences, so it divides every
  equation's own differences and is never larger than the map's alone.  A
  curve with all-even weights cannot force a square root on the map.

**`extra_curve`.**  The rescaler sees only `curve_coeffs` as the curve, and
normalizes all of it by one pivot, so it must be ONE equation; callers with
several generators (genus 4's cubic, the genus-5 rows after the first) rescale
the rest themselves.  In the example, the map and the first quadric both
lacked weight differences, so the fallback needs the other rows:
`genus-general.m` passes every remaining quadric and cubic as
`extra_curve`, a list of `<coeffs, weights>`.  It is consulted only in the
fallback.  The docstring now states the one-equation assumption.

**Result.**  On the example: 3 ratios, all of difference `+-11`, `G = 11`,
`lambda = e^(-i pi/11)` to working precision (`lambda^11 = -1`).  The test
passes end to end at prec 30, about 3 minutes: recognition over `Q`, curve

    X2 X4 - X1 X5,   -X3 X4 + X2 X5,   -X2^2 + X1 X3,
    -X3^3 + X1 X2 X4 + X4 X5^2,   X2 X3^2 - X1^2 X4 - X4^2 X5

(the three 2x2 minors cutting the cubic scroll, and two cubics), and the
sanity check.  The unrescaled rows were already `+-1` here, so this example
shows that the fallback runs and lands in `K`; it does not exercise a
nontrivial `mu`.

## 5. Scope, and what was not changed

- **The old path is untouched** wherever it worked: callers with a
  weight-0 coefficient, or with `sum k_i = 0`, run exactly the old code,
  so genus 1-4 results cannot change.  The new rule would be correct there
  too, but it picks a different Bezout combination, hence a different
  `K`-factor in `lambda`, hence possibly different heights
  (`genus3nonhyperelliptic.m` notes that the choice of combination decides
  the heights).  Making it the only rule is a candidate for the later
  uniform pass, with the suite as referee.
- **Two related adjustments.**  The "weight gcd is ..." warning is now
  printed after the branch, with the gcd actually used (it used to report
  8 on the example).  `TriangleNewtonRescalingData`, read by the Newton
  paths, is NOT assigned after the fallback, since its Bezout coefficients
  would no longer be indexed by `nonzero_inds`; a Newton caller would then
  fail loudly instead of silently.
- **Pivot choice** in step 1 is the largest coefficient, for numerical
  stability; another pivot changes `alpha` by a `K`-factor and so the model
  by a `K`-rational torus element.  Untested for its effect on heights.
- **Precision.**  Large Bezout coefficients `k_m` amplify error in
  `r_m^(k_m)`, as in the old code; not observed to bite.
- **Verification so far:** the trigonal test at prec 30.  The fast suite has
  not yet been run on the change; it is the first job in
  `Runs/jobs-stage1.txt`.

Code: `TriangleRescaleCoefficients` in `Code/recognition.m`; its caller in
step 7 of `Code/genus-general.m`.  Spec: `Doc/SPEC-genus5plus.md` §9.
