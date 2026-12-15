# Open issue: hyperelliptic maps with stride e > 1

*Recorded 2026-12-14; parked, not fixed.  Found by
`Tests/test_genus2_hyp_stride_6T14.m`, written for Doc/SPEC-genus5plus.md
§7 ("at least one hyperelliptic map with e > 1").*

## Setting

The expansion point `P` is a point of the fibre over 0 lying in a cycle of
`sigma_0` of length `s` shorter than `a = Order(sigma_0)`.  Then the
stabilizer has order `e = a / s > 1`, every series is a series in `w^e`
times a fixed power of `w`, and the curve's local parameter at `P` is
`w^e`: valuations in `w` are `e` times curve valuations.  Every passing
hyperelliptic test had `e = 1`.

Test case: LMFDB `6T14-6_6_5.1-a` (genus 2, over Q, passport size 1), with
the triple rotated so the `5.1` element is `sigma_0` and conjugated so its
fixed point is 1: `e = 5`.  Expected answer: the LMFDB curve, map
`1/(1 - phi_LMFDB)`.

## Fixed (2026-12-14, `Code/hyperelliptic.m`)

Both changes reduce to the old code for `e = 1`.

1. `RiemannRochBasisHyperellipticAnalytic` decided odd vs even model by
   comparing `Valuation(y_CC)` with `-(2g+1)` and `-(g+1)`, which are curve
   valuations; it now divides by `e` first.  (Was: "what the heck? not
   even or odd?!?!")
2. `TriangleHyperellipticNumericalCoefficients` built its map matrix from
   `Coefficient(f, e*n)` with `n` starting at `minval`, already a `w`
   valuation; now `Coefficient(f, minval + e*k)`.  (Was: empty numerator,
   index error.)

After these, the map stage is right: kernel of dimension 1, and the map's
coefficients recognize cleanly over Q (`-25/11664`, `5/108`, ...).

## Still broken

The CURVE does not come out rational.  Its recognized coefficients have
about 30-digit heights at prec 40 and about 50 at prec 60: heights growing
with precision, so not rational numbers, not a precision shortfall.  The
recovered relation is `y^2 = c6 x^6 + c4 x^4 + c2 x^2 + c0` (odd powers
of x all zero, `u = 0`), which does not look like the LMFDB curve.  The
wrong exact curve then fails in `RiemannRochBasisHyperellipticExact` (`Sqrt`
of the even model's leading coefficient over Q).

So the hyperelliptic relation found at `e > 1`, or its normalization, is
wrong; the map is not.

## Where to start

Raw data first (the 11T6 lesson): dump the series `x_CC = f_1/f_2`,
`y_CC = x_CC'/f_g` and the relation kernel from `HypRelationKernel` at
`e = 5`, and check the relation against the LMFDB curve (in the analytic
coordinates) before theorizing.  Suspects, unverified: the window or the
weights in `HypRelationKernel` at `e > 1`; the curve weights handed to
`TriangleRescaleCoefficients` (multiples of 5, since they are in `w`).

Reproduce: `magma -bn prec:=40 Tests/test_genus2_hyp_stride_6T14.m`
(degree 6, about 10 s).  The test is not in `Tests/run_tests.sh`.
