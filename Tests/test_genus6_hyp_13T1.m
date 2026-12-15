// Genus 6 but HYPERELLIPTIC: the dispatch must take the existing
// hyperelliptic path, not the Petri branch.  Doc/SPEC-genus5plus.md §9
// (the degree-13 controls).
//
// Degree 13, the CYCLIC cover, shift class (1,1,11): monodromy C13.  The
// passport has size 11; its members are related by the S_3 action, not by
// Galois, so each is defined over Q: DegreeBound := 1, as in the other
// cyclic tests.
//
// THE ANSWER: y^13 = x(1 - x), and with x = w + 1/2,
//
//     X   : w^2 = 1/4 - y^13      over Q,  genus 6
//     phi = w + 1/2,              phi*(1 - phi) = y^13
//
// prec:=<n> on the command line overrides the default (server measurement).

AttachSpec("Code/spec");
prec := assigned prec select StringToInteger(prec) else 30;   // lowest prec tried that passes (server, 2026-12-14)

S13 := Sym(13);
s := S13!(1,2,3,4,5,6,7,8,9,10,11,12,13);
sigma := [s, s, s^11];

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

assert Gamma`TriangleIsHyperelliptic;
assert not assigned Gamma`TrianglePetriCase;
assert Genus(X) eq 6;
assert Degree(BaseRing(X)) eq 1;
assert Degree(phi) eq 13;
assert BelyiMapSanityCheck(sigma, X, phi);

// the closed form, verified on its own
P<yp> := PolynomialRing(Rationals());
Xc := HyperellipticCurve(1/4 - yp^13);
FFc<yy, ww> := FunctionField(Xc);
phic := ww + 1/2;
assert Genus(Xc) eq 6;
assert Degree(phic) eq 13;
assert phic*(1 - phic) eq yy^13;
assert BelyiMapSanityCheck(sigma, Xc, phic);

print "ALL TESTS PASSED";
quit;
