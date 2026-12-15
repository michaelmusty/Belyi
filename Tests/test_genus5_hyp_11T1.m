// Genus 5 but HYPERELLIPTIC: checks that the dispatch takes the existing
// hyperelliptic path, not the Petri branch, and that the path works in
// genus 5.  Doc/SPEC-genus5plus.md §7.
//
// Degree 11, the CYCLIC cover, shift class (1,1,9): monodromy C11.  The
// passport has size 9, but its members are related by the S_3 action on
// {0, 1, oo}, not by Galois, so each is defined over Q; the weak passport
// has size 2, hence DegreeBound := 2 (spec §7).
//
// THE ANSWER: y^11 = x(1 - x), and with x = w + 1/2 this is
//
//     X   : w^2 = 1/4 - y^11      over Q,  genus 5
//     phi = w + 1/2,              phi*(1 - phi) = y^11
//
// prec:=<n> on the command line overrides the default (server measurement).

AttachSpec("Code/spec");
prec := assigned prec select StringToInteger(prec) else 30;   // lowest prec tried that passes (server, 2026-12-14)

S11 := Sym(11);
s := S11!(1,2,3,4,5,6,7,8,9,10,11);
sigma := [s, s, s^9];

assert &*Reverse(sigma) eq Id(S11);
assert Order(sub<S11 | sigma>) eq 11;

Gamma := TriangleSubgroup(sigma);
assert Genus(Gamma) eq 5;

cbin := GetEnv("POWSER_ARNOLDI_BIN");
if cbin eq "" then cbin := "powser_arnoldi"; end if;
retc := System(Sprintf("command -v %o > /dev/null 2>&1 || test -x %o", cbin, cbin));
powseral := (retc eq 0) select "CArnoldi" else "Arnoldi";
printf "PowserAl := %o, prec := %o\n", powseral, prec;

t0 := Cputime();
X, phi, Gamma := BelyiMap(Gamma : prec := prec, DegreeBound := 2, PowserAl := powseral);
printf "BelyiMap took %o s\n", Cputime(t0);

assert Gamma`TriangleIsHyperelliptic;
assert not assigned Gamma`TrianglePetriCase;
assert Genus(X) eq 5;
assert Degree(BaseRing(X)) eq 1;
assert Degree(phi) eq 11;
assert BelyiMapSanityCheck(sigma, X, phi);

// the closed form, verified on its own
P<yp> := PolynomialRing(Rationals());
Xc := HyperellipticCurve(1/4 - yp^11);
FFc<yy, ww> := FunctionField(Xc);
phic := ww + 1/2;
assert Genus(Xc) eq 5;
assert Degree(phic) eq 11;
assert phic*(1 - phic) eq yy^11;
assert BelyiMapSanityCheck(sigma, Xc, phic);

print "ALL TESTS PASSED";
quit;
