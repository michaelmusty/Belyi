// EXPECTED TO FAIL (2026-12-14): the curve is not recovered for e > 1.
// Doc/issue-hyperelliptic-stride.md.  Not in Tests/run_tests.sh.
//
// Hyperelliptic window with a STRIDE e > 1 (Doc/SPEC-genus5plus.md §3a, §7):
// the expansion point lies in a SHORT cycle of sigma_0, so every series is a
// series in w^e and only one column in e carries information.  The old
// unstrided window got this case wrong outright.
//
// LMFDB 6T14-6_6_5.1-a (genus 2, passport size 1, over Q), with the triple
// ROTATED, (s0, s1, soo) -> (soo, s0, s1), so that the 5.1 element becomes
// sigma_0, and conjugated so that its fixed point is 1: the expansion point
// is the unramified point of that fibre, a = 5, s = 1, stride e = 5.
//
// THE ANSWER: the LMFDB curve and map phi; rotation sends phi to
// 1/(1 - phi) (0 -> 1, 1 -> oo, oo -> 0), same curve.

AttachSpec("Code/spec");
prec := assigned prec select StringToInteger(prec) else 40;

S6 := Sym(6);
lm := [S6 | [6,4,2,1,3,5], [2,3,6,1,4,5], [5,2,6,1,3,4]];   // LMFDB triple
assert &*Reverse(lm) eq Id(S6);
c := S6!(1,2);                                             // fixed point of lm[3] is 2
sigma := [lm[3]^c, lm[1]^c, lm[2]^c];
assert &*Reverse(sigma) eq Id(S6);
assert CycleStructure(sigma[1]) eq [<5,1>, <1,1>];
assert #CycleDecomposition(sigma[1])[1] eq 1;              // the point 1 is fixed
assert Order(sigma[1]) div #CycleDecomposition(sigma[1])[1] eq 5;   // stride 5

Gamma := TriangleSubgroup(sigma);
assert Genus(Gamma) eq 2;

cbin := GetEnv("POWSER_ARNOLDI_BIN");
if cbin eq "" then cbin := "powser_arnoldi"; end if;
retc := System(Sprintf("command -v %o > /dev/null 2>&1 || test -x %o", cbin, cbin));
powseral := (retc eq 0) select "CArnoldi" else "Arnoldi";
printf "PowserAl := %o, prec := %o\n", powseral, prec;

t0 := Cputime();
X, phi, Gamma := BelyiMap(Gamma : prec := prec, PowserAl := powseral);
printf "BelyiMap took %o s\n", Cputime(t0);
printf "X = %o\nphi = %o\n", X, phi;

assert Genus(X) eq 2;
assert Degree(BaseRing(X)) eq 1;
assert Degree(phi) eq 6;
assert BelyiMapSanityCheck(sigma, X, phi);

// the closed form, verified on its own, and the curve matched
P<xp> := PolynomialRing(Rationals());
Xc := HyperellipticCurve(xp^6+xp^5+29/16*xp^4+93/64*xp^3+969/1024*xp^2+225/1024*xp+153/2048);
FFc<xx, yy> := FunctionField(Xc);
phic := (5/2*xx^2+5/8*xx+65/64)/(xx^5+15/4*xx^4+45/8*xx^3+135/32*xx^2+405/256*xx+243/1024)*yy
      + (5/2*xx^5+15/8*xx^4+105/32*xx^3+235/128*xx^2+2055/2048*xx-165/4096)/(xx^5+15/4*xx^4+45/8*xx^3+135/32*xx^2+405/256*xx+243/1024);
assert BelyiMapSanityCheck(lm, Xc, phic);
assert BelyiMapSanityCheck(sigma, Xc, 1/(1 - phic));
assert IsIsomorphic(X, ChangeRing(Xc, BaseRing(X)));

print "ALL TESTS PASSED";
quit;
