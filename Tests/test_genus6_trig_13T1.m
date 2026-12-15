// Genus 6, TRIGONAL: the exceptional Petri branch in genus 6, end to end.
// Doc/SPEC-genus5plus.md §9 (the degree-13 controls).
//
// Degree 13, the CYCLIC cover, shift class (1,2,10): monodromy C13.  The
// curve is y^13 = x(1 - x)^2, and y has degree 3: trigonal.  At genus 6 the
// classifier deliberately does not separate trigonal curves from smooth
// plane quintics (spec §1), so the verdict is "Exceptional": 6 quadrics
// (cutting the quartic scroll) and 3 cubics.  Compare
// test_genus6_quintic_13T1.m, the same verdict on a plane quintic.
//
// Defined over Q (S_3-related members), so DegreeBound := 1.  Aut = C13
// fixes P, so A, B and the curve rows sit in single weight classes mod 13:
// the rescaler's no-weight-zero fallback (Doc/adr-rescaling-factor.md).
//
// THE ANSWER: X : y^13 = x(1 - x)^2 over Q, genus 6, phi = x.
//
// prec:=<n> on the command line overrides the default (server measurement).

AttachSpec("Code/spec");
prec := assigned prec select StringToInteger(prec) else 30;   // lowest prec tried that passes (server, 2026-12-14)

S13 := Sym(13);
s := S13!(1,2,3,4,5,6,7,8,9,10,11,12,13);
sigma := [s, s^2, s^10];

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
Xc := Curve(A2, ya^13 - xa*(1 - xa)^2);
phic := FunctionField(Xc)!xa;
assert Genus(Xc) eq 6;
assert Degree(phic) eq 13;
assert BelyiMapSanityCheck(sigma, Xc, phic);

print "ALL TESTS PASSED";
quit;
