# Prescribed exponents, derivative pairs, and proper realizations

This continuation advances Theorem 1.5, Theorem 12.1, and Proposition 11.3.
Their unrestricted versions still have remaining formal proof obligations.
The statements below specify the new quantifiers and actual objects.

Write $f_r(z)=\sum_nF_r(n)z^n$, $t_r(z)=\sum_nT_r(n)z^n$, and let
$A_{r,j},B_{r,j}$ denote the generating series of the canonical companions.
The independence coefficient field is

$$
\mathcal K_{\rm seed}
=\mathbb C(z)\bigl(f_r^{(k)},t_r^{(k)}:r\ge3,\ k\ge0\bigr).
$$

In Lean this is `PrimeJet.field PrimeJet.seeds`. It contains every derivative
of every seed of both families in the actual complex Laurent-series field.

## Every prescribed ordinary exponent at a fixed positive index

For every fixed $j>0$, the entire family
$\{A_{r,j}:r\ge2j+1\}$ is algebraically independent over
$\mathcal K_{\rm seed}$. Any injective finite or infinite prescribed
exponent map $e:I\to\mathbb N$, with
$j<\lfloor(e(i)+1)/2\rfloor$, therefore gives an independent family
$(A_{e(i),j})_{i\in I}$. The first-index result includes every $r\ge3$,
including the cubic and quartic reference series.

The endpoints are `Coincident.OrdinaryPrescribedComplete.all_first_companions`,
`all_at_fixed_index`, and `prescribed_companions` in
[OrdinaryPrescribedComplete](../BinomialPowerSums/OrdinaryPrescribedComplete.lean).
`prescribed_companions_and_all_seeds` also includes every ordinary and
alternating seed value over $\mathbb C(z)$.

The index is fixed in these statements. All prescribed indices and
exponents simultaneously remain a separate part of Theorem 1.5.

## Cofinite extension for both signs

Fix $j>0$ and a finite set $S\subset\mathbb C((z))$. Every ordinary
candidate $A_{r,j}$ is transcendental over $\mathcal K_{\rm seed}(S)$
once $r$ is sufficiently large. The same holds for every alternating
candidate $B_{r,j}$ once its exponent is sufficiently large.

Thus any finite family already independent over $\mathcal K_{\rm seed}$
can be extended by every sufficiently large ordinary or alternating exponent
at any requested positive index. The initial family may mix signs and
indices or contain arbitrary Laurent series. The threshold exists; these
results do not compute a numerical threshold.

The ordinary endpoints are `eventually_transcendental_over_finite` and
`eventually_independent_extension` in
[OrdinaryPrescribedComplete](../BinomialPowerSums/OrdinaryPrescribedComplete.lean).
The alternating endpoints, in the actual exponent, are
`Coincident.SignedPrescribed.eventually_actual_alternating_transcendental`
and `eventually_actual_alternating_extension` in
[CoincidentSignedCofinite](../BinomialPowerSums/CoincidentSignedCofinite.lean).

[AlgebraicCofiniteExtension](../BinomialPowerSums/AlgebraicCofiniteExtension.lean)
proves the generic field argument. It suffices that every infinite set of
candidate indices contain an infinite independent subsequence. Infinitely
many algebraic candidates over a fixed finitely generated algebra would
then contradict finite transcendence degree.

[CoincidentSignedCofinite](../BinomialPowerSums/CoincidentSignedCofinite.lean)
proves that every sufficiently large signed harmonic correction escapes
every finite-dimensional rational power-series subspace. Every infinite
restricted set therefore still has infinite-dimensional span. A basis
chosen from it gives an independent subsequence; half-prime recovery gives
the actual companions.

## Simultaneous prescribed mixed collections

[OrdinaryPrescribedTower](../BinomialPowerSums/OrdinaryPrescribedComplete.lean)
joins the following in one independent family over $\mathbb C(z)$:

| Part | Series included |
| --- | --- |
| Seed values | Every $f_r,t_r$, $r\ge3$ |
| Ordinary first companions | Every $A_{r,1}$, $r\ge3$ |
| Alternating first companion | One prescribed $B_{a+4,1}$, $a\ge0$ |
| Ordinary higher indices | $A_{P(i)+3,i+2}$, $A_{Q(i)+3,i+2}$ for every $i\ge0$ |
| Alternating higher indices | $B_{S(i)+4,i+2}$, $B_{T(i)+4,i+2}$ for every $i\ge0$ |

The maps $P,Q,S,T$ are prescribed, with $P(i)<Q(i)$, $S(i)<T(i)$,
and

$$
i+2<\left\lfloor\frac{P(i)+4}{2}\right\rfloor,\qquad
i+2<\left\lfloor\frac{S(i)+4}{2}\right\rfloor.
$$

The corresponding conditions for $Q(i)$ and $T(i)$ follow from the strict
pair inequalities. The theorem `with_all_seeds` selects no exponent.

[CoincidentMixedPrescribed](../BinomialPowerSums/OrdinaryPrescribedComplete.lean)
gives another endpoint: every prescribed admissible ordinary family at one
fixed positive index coexists with an infinite increasing selection of
alternating exponents at another independently fixed positive index. The
first-index case retains the cubic and quartic ordinary companions, and
all seed values can be included.

## The boundary argument

Define

$$
b_r(n)=\sum_{k=0}^n\binom nk^r(H_n-H_k),\qquad
H_n=\sum_{k=1}^n\frac1k.
$$

[CoincidentHarmonicLimit](../BinomialPowerSums/CoincidentHarmonicLimit.lean)
proves $b_r(n)/F_r(n)\to\log2$ for $r\ge1$. Its stronger theorem permits the positive
exponent to vary with $n$. The proof squeezes the ratio between a central
harmonic-number difference and the previously proved bound $\log2$.
It requires no factorial asymptotic formula.

For $r\ge5$, put $a_n=F_r(n)/2^{rn}$, $c_n=b_r(n)/2^{rn}$.
Both sums converge, $a_n>0$, and $\sum c_n<\log2\sum a_n$.
A sufficiently high derivative has divergent boundary sum, since

$$
\frac{(n+r)!}{n!}a_{n+r}
\ge\left(\frac1{r+1}\right)^r>0.
$$

At the least such derivative order, a positive power-series ratio lemma
gives quotient limit $\log2$ as $x\uparrow1$. If the numerator were
an analytic multiple $q$ of the seed, the product rule would give the
same limit $q(1)$: all lower-derivative contributions vanish after
division by the divergent derivative. Continuity would force
$\sum c_n=q(1)\sum a_n$, contradicting the strict gap.

The generic theorem is `PowerSeriesBoundaryQuotient.no_analytic_factor` in
[PowerSeriesBoundaryQuotient](../BinomialPowerSums/PowerSeriesBoundaryQuotient.lean).
Its actual specialization is `no_analytic_boundary_factor` in
[CoincidentBoundaryNonextension](../BinomialPowerSums/CoincidentBoundaryNonextension.lean).
[ScalarSeriesDerivatives](../BinomialPowerSums/ScalarSeriesDerivatives.lean)
and [PositiveSeriesBoundary](../BinomialPowerSums/PositiveSeriesBoundary.lean)
prove the derivative formulas and boundary limits.

In a finite relation, the greatest exponent has its boundary strictly
inside the convergence disks of every smaller seed and harmonic numerator. The relation would give
the prohibited analytic multiple.
[CoincidentRealEvaluation](../BinomialPowerSums/CoincidentRealEvaluation.lean)
and [CoincidentAffineEvaluation](../BinomialPowerSums/CoincidentAffineEvaluation.lean)
justify passage from formal relations to convergent values by clearing
denominators; they require no convergence of the reciprocal seed.
[CoincidentPrescribedAnalytic](../BinomialPowerSums/CoincidentPrescribedAnalytic.lean)
then proves independence of the prescribed harmonic family. The prime-digit
and companion recovery theorems give algebraic independence.

## Higher derivative pairs

[HigherJetRatioRational](../BinomialPowerSums/HigherJetRatioRational.lean)
extends Lucas reduction to arbitrary derivative orders: an algebraic
quotient $D^l f/D^k f$ of an integral Lucas series, with nonzero denominator
constant term and $k\le l$, is rational. Uniform degree bounds modulo
primes and [BoundedFractionLift](../BinomialPowerSums/BoundedFractionLift.lean)
give a characteristic-zero polynomial relation.

For every actual ordinary or alternating seed $f$ at exponent $r\ge3$,
[HigherSeedPairs](../BinomialPowerSums/HigherSeedPairs.lean) proves that
$f^{(k)},f^{(l)}$ are algebraically independent over $\mathbb C(z)$
exactly when they are linearly independent over that field.
[HigherSeedPairs](../BinomialPowerSums/HigherSeedPairs.lean)
applies this below the least differential order, and unconditionally when
$0\le k<l<2(w-1)$, with $w$ the seed's recurrence width.

[FifthDerivativePairs](../BinomialPowerSums/FifthDerivativePairs.lean)
proves independence of $f_5^{(k)},f_5^{(l)}$ for every distinct pair of
nonnegative orders. A logarithmic solution excludes rational proportionality:
its higher derivative has a nonzero leading pole that a regular coefficient
times the lower derivative cannot match.
[LogarithmicDerivativePairs](../BinomialPowerSums/LogarithmicDerivativePairs.lean)
formalizes this obstruction.

The same fifth-power module proves that, for every $k\ge0$, the four
consecutive derivatives $f_5^{(k)},\ldots,f_5^{(k+3)}$ form a **linear** basis
of the actual derivative module. They also generate the full derivative
field:

$$
\mathbb C(z)(f_5^{(k)},\ldots,f_5^{(k+3)})
=\mathbb C(z)(f_5^{(n)}:n\ge0).
$$

The endpoints are `shifted_derivatives_independent`, `shifted_derivatives_span`,
and `four_consecutive_generate`. Simplicity supplies the linear basis:
a dependence before the fourth vector would make a proper prefix span
stable under the connection. Field generation follows from equality of
these linear spans. Joint algebraic independence of the four generators,
and the complete higher predicted transcendence lengths, remain separate
proof obligations.

## Smooth proper realizations

[SmoothAffineCompactification](../geometry/BoundaryStrata/SmoothAffineCompactification.lean)
constructs a smooth proper integral compactification of any smooth integral
finite-type affine algebra over a field of characteristic zero. Strong
resolution preserves the entire affine open; boundary resolution gives
simple normal crossings, and the relative dimension is preserved.

[SmoothAffineComparison](../geometry/BoundaryStrata/SmoothAffineComparison.lean)
supplies affine acyclicity for finite projective modules of differential
forms, removing the previous freeness restriction. It gives the actual
Katz–Oda and logarithmic horizontal comparisons.

[TorusProperDegree](../geometry/BoundaryStrata/TorusProperDegree.lean)
applies them to both literal torus hypersurfaces. A nonscalar simple seed
constituent has a smooth proper realization in some degree at most $r-2$.
For the actual ordinary fifth-power minimal module, simplicity and the
degree-zero obstruction are discharged, giving a proper realization in a
degree $m$ with $1\le m\le3$. The extracted realization may lie on
one of the actual smooth proper boundary strata; the constructed ambient
compactification itself retains relative dimension $r-2$. Under an explicit
hypothesis excluding every smaller smooth degree, the comparison places
the constituent in degree $r-2$ on that same ambient compactification.

The construction uses a projective closure and resolution, but its bundled
structural-map endpoint states `IsProper`. Formal projectivity of the
composite map, including its global embedding in finite projective space,
is still required for Proposition 11.3's projective wording.
Excluding degrees one and two for the fifth-power module is still required
to conclude exact minimal degree three.

## Remaining unrestricted statements

| Assertion | Remaining formal work |
| --- | --- |
| Theorem 1.5 | Every prescribed simultaneous collection of both signs and all companion indices; in particular every prescribed signed exponent set at a fixed index. |
| Theorem 12.1 | Complete higher-jet bases, exact relative transcendence degrees, and general differential-Galois-group comparisons. Pairwise independence does not determine these lengths. |
| Proposition 11.3 | General seed simplicity, projectivity of the structural map, and exclusion of all smaller smooth cohomological degrees. The fifth-power proper bound alone does not identify degree three. |

The exact eleven-jet theorem for the two cubics and ordinary quartic, the
cubic projective realizations, and previous infinite mixed selections remain
available; see the [theorem guide](revised-results.md).

## Verification

The project pins Lean 4.33.1, Mathlib, and the resolution dependency. All 24
added proof modules (21 core and 3 geometry) passed fresh compilation with
warnings treated as errors. The root import check covers every intended core
module. The continuation and geometry audits
replay serialized declaration types and proof bodies through Lean's kernel,
compare each body with its declared type, reject project axioms and unsafe
or partial declarations in their targets, and allow only `propext`,
`Classical.choice`, and `Quot.sound` as axiom dependencies.

Public statements are indexed in
[MainResults](../verification/MainResults.lean). Verification code is in
[ContinuationAudit](../verification/ContinuationAudit.lean),
[Audit](../verification/Audit.lean), and the
[geometry audit](../geometry/Audit.lean).

The final local checks completed successfully on 13 December 2026:

| Check | Verified scope |
| --- | --- |
| Core aggregate | All 1,117 core proof modules imported; source/import sets agree. |
| Public entry points | 936 named checks and the concrete manuscript examples. |
| Full core axiom audit | 25,647 serialized entries in 1,118 modules; 25,586 distinct declaration names. |
| Strict continuation kernel replay | 3,883 declaration types and 3,868 bodies in 153 modules; 3,880 distinct names. |
| Full geometry axiom audit | 589 serialized entries in 27 modules; 589 distinct names. |
| Strict geometry kernel replay | 313 declaration types and 310 bodies in 12 modules; 313 distinct names. |

The strict replay includes every added proof module as well as the earlier
continuation targets. It checks private and generated declarations, not
only the named public endpoints. All axiom closures passed the three-axiom
allowlist above, and no error or warning remained.

The existing source files were matched against the compiled baseline before
the continuation; the new modules were compiled separately before the
aggregate and audit runs. The configured [core workflow](../.github/workflows/verify.yml)
and [geometry workflow](../.github/workflows/geometric-resolution.yml)
reproduce the Lake builds and audits using the pinned dependencies.
