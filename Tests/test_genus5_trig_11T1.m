// Genus 5, TRIGONAL: the exceptional Petri branch, end to end.
// Doc/SPEC-genus5plus.md §7.
//
// Degree 11, the CYCLIC cover, shift class (1,2,8): monodromy C11.  The
// curve is y^11 = x(1 - x)^2, whose y has a single pole, of order 3, over
// x = oo: trigonal, so the canonical ideal needs 3 quadrics AND 2 cubics.
// Each member of the passport is defined over Q (the members are related
// by the S_3 action, not by Galois), and the weak passport has size 2,
// hence DegreeBound := 2 (spec §7).  Aut = C11 fixes P, so the rescaler's
// weight gcd is genuine (spec §9) and the root it takes does not matter.
//
// THE ANSWER: X : y^11 = x(1 - x)^2 over Q, genus 5, phi = x.
//
// prec:=<n> on the command line overrides the default (server measurement).

AttachSpec("Code/spec");
prec := assigned prec select StringToInteger(prec) else 30;   // passes at 30 (about 3 min, laptop), 40 and 60

S11 := Sym(11);
s := S11!(1,2,3,4,5,6,7,8,9,10,11);
sigma := [s, s^2, s^8];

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

assert not Gamma`TriangleIsHyperelliptic;
assert Gamma`TrianglePetriCase eq "Trigonal";
assert Gamma`TriangleCanonicalGeneratorDegrees eq [2, 2, 2, 3, 3];
assert Gamma`TriangleFormDegree eq 3;
assert Genus(X) eq 5;
assert Degree(BaseRing(X)) eq 1;
assert Degree(phi) eq 11;
assert BelyiMapSanityCheck(sigma, X, phi);

// the closed form, verified on its own
A2<xa, ya> := AffineSpace(Rationals(), 2);
Xc := Curve(A2, ya^11 - xa*(1 - xa)^2);
FFc := FunctionField(Xc);
phic := FFc!xa;
assert Genus(Xc) eq 5;
assert Degree(phic) eq 11;
assert BelyiMapSanityCheck(sigma, Xc, phic);

print "ALL TESTS PASSED";
quit;
