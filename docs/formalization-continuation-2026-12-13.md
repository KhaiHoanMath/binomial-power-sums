# Further formalization of the three remaining assertions

For subsequent advances, see [the infinite coincident family and generic hypersurfaces](formalization-unbounded-2026-12-13.md). The statements and verification counts below describe the cited earlier proof revision.

This continuation follows the [earlier update](formalization-2026-12-13.md).
The three general assertions are still not fully formalized.

| Target | New result | Remaining |
| --- | --- | --- |
| Theorem 1.5 | Any three ordinary first companions; the four ordinary exponents $3,4,5,6$; and infinite mixed families including five companions at the first index, jointly with all seeds. | Arbitrarily many coincident companions. |
| Theorem 12.1 | Simplicity of the actual fifth-power minimal module over $\mathbb Q(z)$; a full four-dimensional local solution system with maximal logarithmic block; a four-dimensional conifold system with rank-one variation; exact indicial identities. | Exact higher relative transcendence lengths and the prescribed algebraic independence. |
| Proposition 11.3 | Degree-sensitive extraction of simple constituents on the actual resolved boundary; formal blocks of lengths three and four for the quartic and fifth-power minimal scalar modules. | The uniform lower-degree obstruction, the local-to-geometric comparison, and general degree-$r-2$ realization and minimality. |

The earlier cubic compactifications and fifth-power differential-order
classification are not counted as new results of this continuation.

## Three coincident ordinary companions

Write $\mathcal A_{r,1}(z)=\sum_n A_{r,1}(n)z^n$ for the canonical first
positive ordinary companion, and put

$$
K_{\mathrm{seeds}}=\mathbb C(z)(F_r^{(a)},T_r^{(a)}:r\ge3,\ a\ge0).
$$

[`Coincident.OrdinaryBlocks.ordinary_triple`](../BinomialPowerSums/CoincidentOrdinaryTriple.lean)
proves algebraic independence of
$\mathcal A_{r,1},\mathcal A_{s,1},\mathcal A_{t,1}$ over this field for
every $3\le r<s<t$. There is no upper bound on the exponents.
`ordinary_three_four_five` gives the first new concrete case.

The proof retains a correction modulo $p^2$ and a second full-prime
block. Two combinations cancelling the leading direction acquire
independent directions. A Jacobian argument proves their algebraic
independence, and the original weight-two companion supplies a third
transcendental extension. The determinant is uniform in the exponents:
it reduces to strict discrete convexity of

$$
h(n)=\frac{2^n-1}{n+1},\qquad
h(n+2)-2h(n+1)+h(n)
=\frac{2^n(n^2+n+2)-2}{(n+1)(n+2)(n+3)}>0\quad(n\ge1).
$$

See [`CoincidentConvexity`](../BinomialPowerSums/CoincidentConvexity.lean),
[`FullPrimeField`](../BinomialPowerSums/FullPrimeField.lean), and
[`CoincidentOrdinaryBlocks`](../BinomialPowerSums/CoincidentOrdinaryBlocks.lean).

[`Coincident.MixedTriple.with_all_seeds`](../BinomialPowerSums/CoincidentMixedTriple.lean)
proves joint algebraic independence over $\mathbb C(z)$ of all seeds,
three ordinary and one alternating companion at $j=1$, and two ordinary
and two alternating companions at every $j\ge2$. The three ordinary
exponents are arbitrary increasing integers at least three; the
alternating first exponent is at least four. The higher pairs satisfy
the explicit ordering and admissibility inequalities in the theorem.
This is an infinite-family theorem with four first companions in that
arrangement. Arbitrary coincident multiplicity remains unformalized.

## Four ordinary first companions and a five-companion mixed family

[`Coincident.HarmonicDigits.ordinary_three_four_five_six`](../BinomialPowerSums/CoincidentOrdinaryFour.lean)
proves algebraic independence over $K_{\mathrm{seeds}}$ of

$$
\mathcal A_{3,1},\quad\mathcal A_{4,1},\quad
\mathcal A_{5,1},\quad\mathcal A_{6,1}.
$$

This four-exponent theorem uses one further prime block. Write
$H_n=\sum_{k=1}^n1/k$ and

$$
\mathcal H_r(z)=r\sum_{n\ge0}\sum_{k=0}^n
\binom nk^r(H_n-H_k)z^n,\qquad h_r=\mathcal H_r/F_r.
$$

The two normalized harmonic combinations

$$
B_5=h_5-2h_4+h_3,\qquad B_6=h_6-3h_4+2h_3
$$

are algebraically independent over $K_{\mathrm{seeds}}$.
The checked coefficients are

$$
[z^2]B_5=28,\quad [z^3]B_5=644,\qquad
[z^2]B_6=120,\quad [z^3]B_6=3678.
$$

Thus $28B_6-120B_5$ has its first nonzero coefficient at degree three,
equal to $25704$. The full prime-digit congruence for $h_r$ transfers
these facts to the first nonintegral coefficients at $2p$ and $3p$.
[`CoincidentHarmonicSeparation`](../BinomialPowerSums/CoincidentHarmonicSeparation.lean)
proves the resulting two successive transcendental extensions.

For $r=4,5,6$, set

$$
Y_r=\frac{\mathcal A_{r,1}}{r(r+1)F_r}
    -\frac{\mathcal A_{3,1}}{12F_3},\qquad
x=Y_4,\quad y_0=Y_5-2Y_4,\quad y_1=Y_6-3Y_4.
$$

The prime-block relations induce the polynomial flow

$$
x\longmapsto x+(h_4-h_3)t+\tfrac12t^2,\qquad
y_0\longmapsto y_0+B_5t,\qquad
y_1\longmapsto y_1+B_6t.
$$

The top weighted part, with weights $(2,1,1)$, cannot vanish because
$B_5,B_6$ are algebraically independent. This proves independence of
the three normalized coordinates. The original cubic companion then
adds a fourth transcendental extension by its larger denominator jump.
[`CoincidentFourRecovery`](../BinomialPowerSums/CoincidentFourRecovery.lean)
checks recovery of the original four companions over the seed field.

The coefficient ring used for this argument is the intersection of
the integral prime-window ring with the inverse image of the seed
field. [`FullPrimeSeedRing`](../BinomialPowerSums/FullPrimeSeedRing.lean)
proves that the seed field is algebraic over this ring and verifies
the scalar transfer. The polynomial-flow and top-weight arguments are
general theorems in [`FullPrimeFlow`](../BinomialPowerSums/FullPrimeFlow.lean),
[`ParabolicPolynomial`](../BinomialPowerSums/ParabolicPolynomial.lean), and
[`FullPrimeParabolic`](../BinomialPowerSums/FullPrimeParabolic.lean).

Finally, [`Coincident.MixedFour.with_all_seeds`](../BinomialPowerSums/CoincidentMixedFour.lean)
combines these four ordinary first companions with one alternating
first companion of any exponent at least four, all seeds of both
families, and two ordinary and two alternating companions at every
higher index. All are jointly algebraically independent over
$\mathbb C(z)$ under the explicit higher-tail admissibility conditions.
This gives five coincident companions at $j=1$ in that arrangement.
The four ordinary exponents here are specifically $3,4,5,6$;
arbitrary increasing triples remain covered by the preceding theorem.

## Actual fifth-power equations and logarithmic solutions

[`FifthConifoldSeed`](../BinomialPowerSums/FifthConifoldSeed.lean)
connects the actual binomial sequence, using its certified recurrence,
to the Euler and ordinary-derivative equations. The order-four operator
has leading coefficient

$$
a_4(z)=z^4(4z-7)^2(32z-1)(z^2-11z-1).
$$

At $z=1/32$, put $x=32z-1$. Exact resonant recursions construct a
four-dimensional space of solutions $u(x)+v(x)\ell$ inside
$\mathbb C((x))(\ell)$, with $d\ell/dx=x^{-1}$ and $d/dz=32d/dx$.
Translation $\tau(\ell)=\ell+1$ preserves the constructed solution
space; $\tau-1$ has rank one and square zero and is nonzero.
[`FifthConifoldField`](../BinomialPowerSums/FifthConifoldField.lean)
checks the field realization, the original ordinary equation, and the
rank computation. This is an actual local solution space of the
certified operator, not an abstract Jordan matrix.

[`FifthConifoldModule`](../BinomialPowerSums/FifthConifoldModule.lean)
then places this construction on the original $\mathbb Q(z)$-module.
It checks the affine embedding $z\mapsto(x+1)/32$ and its compatibility
with $d/dz=32d/dx$. The resulting space of horizontal functionals has
complex dimension four, is preserved by the logarithm translation,
and has square-zero variation of exact rank one.

[`FifthConifoldFullSolutions`](../BinomialPowerSums/FifthConifoldFullSolutions.lean)
proves completeness: every horizontal functional in this field has
unique coordinates in the constructed system. Its first variation
lies on the same nonzero one-dimensional line, and its second
variation is zero. Thus the rank-one calculation describes the entire
horizontal solution space in this formal field.

At the origin, recursive inhomogeneous equations construct solutions
with top logarithmic coefficients $F_4\ell^2$ and $F_5\ell^3$:

$$
(\tau-1)^2y_4=2F_4\ne0,\quad(\tau-1)^3y_4=0,
\qquad
(\tau-1)^3y_5=6F_5\ne0,\quad(\tau-1)^4y_5=0.
$$

[`QuarticMonodromy`](../BinomialPowerSums/QuarticMonodromy.lean) and
[`FifthFrobeniusBlock`](../BinomialPowerSums/FifthFrobeniusBlock.lean)
attach these to the minimal scalar modules. Their
`quartic_minimal_with_long_block` and `fifth_minimal_with_long_block`
theorems combine exact least order, a concrete annihilator with nonzero
leading coefficient, quotient rank, and the local `HasLongBlock`
property. Top variation remains nonzero after every positive integral
power of the translation.
[`LocalBlockTransport`](../BinomialPowerSums/LocalBlockTransport.lean)
transports such blocks through compatible injective differential
algebra maps.

[`HigherLogConstants`](../BinomialPowerSums/HigherLogConstants.lean)
proves that the constants of this logarithm field are exactly
$\mathbb C$. More generally, adjoining a primitive transcendental
element adds no constants when its prescribed derivative has no
primitive in the coefficient field. The concrete Laurent obstruction
uses the zero residue of every derivative and the nonzero residue of
$1/x$. Thus the constant-field hypothesis for these local constructions
is discharged, rather than assumed.

[`FifthIndicial`](../BinomialPowerSums/FifthIndicial.lean) certifies
Taylor vanishing and indicial identities at every singular point:

| Point | Exponents |
| --- | --- |
| $0$ | $0,0,0,0$ |
| $1/32$ and each root of $z^2-11z-1$ | $0,1,1,2$ |
| $7/4$ | $0,1,3,4$ |
| $\infty$ | $1,1,1,1$ |

The [separate mathematical note](fifth-irreducibility-route.md) uses
these identities and classical Fuchs theory to exclude proper right
factors. The general factor and Fuchs-relation theorems used there are
not formalized here; the note is not a Lean irreducibility theorem.
The finite obstruction table itself is now checked in
[`FifthFuchsObstruction`](../BinomialPowerSums/FifthFuchsObstruction.lean):
every local exponent selection for proper orders one, two, and three
has Wronskian-degree lower bound $1,2,1$, respectively, and extra
nonnegative contributions cannot give degree zero.

### Simplicity of the actual fifth-power module

[`FifthFrobenius.fifth_simple`](../BinomialPowerSums/FifthSimple.lean)
proves simplicity of the actual minimal scalar module over
$\mathbb Q(z)$. This uses a second route, independent of the general
Fuchs-relation bridge in the mathematical note.

[`FifthFundamentalMatrix`](../BinomialPowerSums/FifthFundamentalMatrix.lean)
proves that the four successive variations of the constructed
logarithmic solution have a nonzero Wronskian. An exact specialization
of the formal Euler matrix has determinant $1296$. The change from
Euler derivatives to ordinary derivatives preserves nonvanishing.
[`FifthFullSolutions`](../BinomialPowerSums/FifthFullSolutions.lean)
then shows that the corresponding horizontal functionals form a full
solution system and that every horizontal functional has a
constant-coefficient expansion in that basis. The constants are the
already identified field $\mathbb C$.

[`FifthCommonTop`](../BinomialPowerSums/FifthCommonTop.lean)
proves that every nonzero horizontal functional has an iterated
variation equal to a nonzero multiple of the top functional. The
iteration number is at most three.
[`FifthSeedFunctional`](../BinomialPowerSums/FifthSeedFunctional.lean)
identifies that top functional with six times evaluation on $F_5$.
The minimal differential order of $F_5$ makes this evaluation injective.
Finally, [`FrobeniusSimplicity`](../BinomialPowerSums/FrobeniusSimplicity.lean)
shows that a proper stable submodule would give a nonzero horizontal
functional vanishing on it; all its variations would also vanish
there, contradicting injectivity of the top functional. Thus every
hypothesis of the simplicity criterion is discharged for this module.

The theorem `FifthFrobenius.fifth_simple_full_block` packages
simplicity, rank four, the full local solution system, and the maximal
formal local block. Its scalar field is explicitly $\mathbb Q(z)$.

These translations are formal differential-field automorphisms. The
checked statements do not identify analytic monodromy in a common
Picard–Vessiot field, determine the global differential Galois group, or
prove algebraic independence of four fifth-power derivatives. Exact
linear differential order alone does not imply that independence.
The origin and conifold constructions use their respective parameter
embeddings and derivations; their actions have not been identified in
one global representation.

## Degree-sensitive geometry

[`DivisorialLog.simple_log_constituent_nonnegative`](../BinomialPowerSums/DivisorialMiddleDegree.lean)
uses the actual horizontal weight filtration. A nonzero simple
constituent in degree $q\ge0$ occurs either in degree $q$ on the smooth
proper ambient, or in degree $q-a$ on an actual $a$-fold boundary
intersection, with $1\le a\le q$. Negative degrees are excluded by
vanishing of hypercohomology of the nonnegative de Rham complex. No
additional residue filtration or degeneration hypothesis is assumed.

[`BoundaryStrata/MiddleDegree.lean`](../geometry/BoundaryStrata/MiddleDegree.lean)
applies this to the compactification constructed by resolution.
`ResolvedOpen.simple_face_constituent` starts from the original affine
face and its actual horizontal comparison.
`BoundaryResolution.face_simple_proper_degree_le` constructs a smooth
proper realization in some degree $n\le q$.

`ResolvedOpen.simple_face_in_ambient_of_minimal` lifts the constituent
to degree $q$ on that specific ambient if every lower smooth degree
excludes it. This exclusion is an explicit hypothesis. Establishing it
uniformly for the binomial modules, and identifying the required
constituent in degree $r-2$, remain part of Proposition 11.3.

The formal blocks supply useful local data. A full lower-degree
obstruction also needs the comparison of solution fields and the
monodromy bound for arbitrary smooth varieties. The field
$\mathbb C((z))(\ell)$ lacks general ramified algebraic solutions and
is not silently treated as a universal solution field.

## Verification

The root library imports every new proof file. The public theorem index
and whole-project axiom audit are retained. A separate continuation
audit replays each new serialized definition or proof body through
Lean's kernel and compares its type with the declared type. It rejects
new axioms and unsafe or partial declarations; axiom dependencies are
restricted to `propext`, `Classical.choice`, and `Quot.sound`.
The companion geometry audit includes the resolved-face degree results.
For proof revision [`88cbb563c517`](https://github.com/KhaiHoanMath/binomial-power-sums/tree/88cbb563c5176619279ad7243744be57038057a6),
strict local compilation succeeded for all 52 new core modules. The
continuation audit rechecked 1,692 serialized declaration types and
1,686 bodies, representing 1,692 distinct names. The three final
four-companion modules also compile with the default heartbeat limit
and normal kernel transparency. The final library imports all 1,016
core proof modules, and all 771 manuscript entry points pass. The
whole-project audit examines 23,456 serialized entries in 1,017 modules
(23,401 distinct names). The root and geometry READMEs give the exact
commands.
