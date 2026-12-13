# Further formalization of the three remaining assertions

This continuation follows the [earlier update](formalization-2026-12-13.md).
The three general assertions are still not fully formalized.

| Target | New result | Remaining |
| --- | --- | --- |
| Theorem 1.5 | Any three ordinary first companions are algebraically independent over all seed derivatives. A larger infinite mixed family is jointly independent. | Arbitrarily many coincident companions. |
| Theorem 12.1 | Actual fifth-power local equations, a four-dimensional conifold solution space with rank-one variation, exact indicial identities, and a length-four formal local block in the minimal scalar module. | Exact higher relative transcendence lengths and the prescribed algebraic independence. |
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
arrangement. Arbitrary coincident multiplicity remains open.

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

[`FrobeniusSimplicity`](../BinomialPowerSums/FrobeniusSimplicity.lean)
gives a separate general criterion: a full system of scalar solutions
is simple if every nonzero solution functional has a nonzero multiple
of a fixed injective functional as an iterated top variation. Its
full-system and common-top hypotheses remain explicit. This criterion
alone is not counted as simplicity of the fifth-power module.

These translations are formal differential-field automorphisms. The
checked statements do not identify analytic monodromy in a common
Picard–Vessiot field, determine the global differential Galois group, or
prove algebraic independence of four fifth-power derivatives. Exact
linear differential order alone does not imply that independence.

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
The root and geometry READMEs give the exact commands.
