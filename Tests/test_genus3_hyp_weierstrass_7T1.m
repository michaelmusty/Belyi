// Hyperelliptic test centred at a WEIERSTRASS point (Doc/SPEC-genus5plus.md
// §3a, §7): there x has a double pole, the relation reads
// y^2 = x^(2g+1) + ..., and the window must start at the measured minimum
// valuation, below the old formula 2 val(y).
//
// The cyclic cover y^7 = x(1 - x), shift class (1,1,5): genus 3 and
// hyperelliptic, t^2 = 1/4 - y^7 with x = t + 1/2.  The point over x = oo is
// the point at infinity of that odd-degree model, a Weierstrass point.  The
// triple is ROTATED, (s0, s1, soo) -> (soo, s0, s1), so that this point is
// the expansion point (over 0); the map becomes 1/(1 - x).
//
// Defined over Q (S_3-related members), so DegreeBound := 1.

AttachSpec("Code/spec");
prec := assigned prec select StringToInteger(prec) else 40;

S7 := Sym(7);
s := S7!(1,2,3,4,5,6,7);
sigma := [s^5, s, s];                 // (s, s, s^5) rotated
assert &*Reverse(sigma) eq Id(S7);

Gamma := TriangleSubgroup(sigma);
assert Genus(Gamma) eq 3;

cbin := GetEnv("POWSER_ARNOLDI_BIN");
if cbin eq "" then cbin := "powser_arnoldi"; end if;
retc := System(Sprintf("command -v %o > /dev/null 2>&1 || test -x %o", cbin, cbin));
powseral := (retc eq 0) select "CArnoldi" else "Arnoldi";
printf "PowserAl := %o, prec := %o\n", powseral, prec;

t0 := Cputime();
X, phi, Gamma := BelyiMap(Gamma : prec := prec, DegreeBound := 1, PowserAl := powseral);
printf "BelyiMap took %o s\n", Cputime(t0);
printf "X = %o\nphi = %o\n", X, phi;

assert Gamma`TriangleIsHyperelliptic;
assert Genus(X) eq 3;
assert Degree(BaseRing(X)) eq 1;
assert Degree(phi) eq 7;
assert BelyiMapSanityCheck(sigma, X, phi);

// the closed form: t^2 = 1/4 - y^7, phi = 1/(1 - x) = 1/(1/2 - t); its zero
// (the expansion point) is the point at infinity, a Weierstrass place
P<yp> := PolynomialRing(Rationals());
Xc := HyperellipticCurve(1/4 - yp^7);
FFc<yy, tt> := FunctionField(Xc);
phic := 1/(1/2 - tt);
assert Genus(Xc) eq 3;
assert Degree(phic) eq 7;
assert BelyiMapSanityCheck(sigma, Xc, phic);
// on the odd-degree model the Weierstrass point at infinity is the unique
// pole of yy (the x-coordinate)
assert Zeros(phic) eq Poles(yy) and #Poles(yy) eq 1;
// No IsIsomorphic(X, Xc) over Q: with Aut = C7 the Belyi pair has Q-models
// that are twists (y^2 = 4x^7 + 1/4 here, isomorphic to Xc over Q(4^(1/7))).

print "ALL TESTS PASSED";
quit;
