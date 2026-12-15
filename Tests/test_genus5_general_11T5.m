// Genus 5, Petri-GENERAL: three quadrics in P^4 and nothing else.
//
// A REFERENCE COMPUTATION, not in Tests/run_tests.sh: about 45 min at prec 80
// on the server.  Run it by hand after changes to recognition or the map
// stage.  A cheaper Petri-general test is wanted (Doc/genus-general.md).
// Doc/SPEC-genus5plus.md §7, §8 (the Stage-1 reference computation).
//
// 11T5 = PSL(2,11), degree 11, the one genus-5 passport, of size 2.  The two
// members put s^2 and s^(-2) (s an 11-cycle) in the same slot: the two
// classes of 11-cycles of PSL(2,11), swapped by the outer automorphism.  So
// the field of definition has degree at most 2; nothing smaller is assumed
// here.  Stage 0 found both members "General", centre a generic point
// (orders of vanishing [0,1,2,3,4]).
//
// The triples are inlined (PassportRepresentatives is not deterministic
// across sessions); they are PassportRepresentatives(TransitiveGroup(11, 5)
// : genus := 5) after SetSeed(1), as in Code/petri_stage0.m, Magma 2.29-9.
//
// member:=<1|2>, prec:=<n> and verbose:=<level> on the command line (server
// measurement; verbose:=1 shows the recognized coefficients and each stage);
// no closed form is known, so the sanity check is the referee.

AttachSpec("Code/spec");
prec := assigned prec select StringToInteger(prec) else 80;   // member 1: spurious fit at 60, passes at 80
member := assigned member select StringToInteger(member) else 1;
if assigned verbose then SetVerbose("Shimura", StringToInteger(verbose)); end if;

S11 := Sym(11);
triples := [
  [S11 | [3,4,5,6,7,8,9,10,11,1,2], [11,5,2,8,10,1,6,9,3,7,4], [5,1,6,3,9,11,2,7,10,4,8]],
  [S11 | [10,11,1,2,3,4,5,6,7,8,9], [2,7,4,10,1,3,8,11,5,9,6], [6,3,9,11,2,7,10,4,8,5,1]]
];
sigma := triples[member];

assert &*Reverse(sigma) eq Id(S11);
assert #sub<S11 | sigma> eq 660;

Gamma := TriangleSubgroup(sigma);
assert Genus(Gamma) eq 5;

cbin := GetEnv("POWSER_ARNOLDI_BIN");
if cbin eq "" then cbin := "powser_arnoldi"; end if;
retc := System(Sprintf("command -v %o > /dev/null 2>&1 || test -x %o", cbin, cbin));
powseral := (retc eq 0) select "CArnoldi" else "Arnoldi";
printf "PowserAl := %o, prec := %o, member := %o\n", powseral, prec, member;

t0 := Cputime();
X, phi, Gamma := BelyiMap(Gamma : prec := prec, PowserAl := powseral);
printf "BelyiMap took %o s\n", Cputime(t0);
printf "K = %o\nX = %o\nphi = %o\n", BaseRing(X), X, phi;

assert not Gamma`TriangleIsHyperelliptic;
assert Gamma`TrianglePetriCase eq "General";
assert Gamma`TriangleCanonicalGeneratorDegrees eq [2, 2, 2];
assert Gamma`TriangleFormDegree eq 3;
assert Genus(X) eq 5;
// K = Q(sqrt(-11)): the two classes of 11-cycles of PSL(2,11) are conjugate
// over it (member 1, prec 80, server 2026-12-14: x^2 - x + 3)
assert Degree(BaseRing(X)) eq 2;
assert Discriminant(Integers(BaseRing(X))) eq -11;
assert Degree(phi) eq 11;
assert BelyiMapSanityCheck(sigma, X, phi);

print "ALL TESTS PASSED";
quit;
