# Invariant forms and the number of independent derivatives

See also the [complete proof of Proposition 11.3](projective-curvature.md) for the middle-degree result.

This report describes an earlier proof revision. The [joint image and derivative basis report](formalization-joint-images-2026-12-15.md) supersedes the ranges and open questions below for Theorems 1.4, 1.5 and 12.1.

[Checked proof revision](https://github.com/KhaiHoanMath/binomial-power-sums/tree/25bcb48604c67aa12313c8774d9ebd93176a9a34) · [Lean statements](../verification/MainResults.lean) · [Guide by theorem number](revised-results.md)

A label $f$ specifies the sign and exponent $r\ge3$. In Lean the constructor argument is $r-3$, so `Label.alternating 1` denotes $T_4$. The seed of a recurrence space is its original binomial sum. Throughout this note, $K=\mathbb C(z)$ and $y_{f,j}$ is the ordinary generating series of the $j$-th canonical companion, numbered from zero. For a fixed label, let $m$ be the recurrence order and $d$ the seed differential order. Put

$$
h=\left\lfloor\frac{r+2}{4}\right\rfloor,\qquad
e=\begin{cases}0&r\text{ odd},\\1&r\text{ even}.\end{cases}
$$

The first $h$ companions satisfy the homogeneous seed equation. Each of the others has a rational right-hand side. Write $D_t$ for the field generated over $K$ by the companions for $f\in t$ and all their derivatives. The proposed tuple $J_t$ consists of the derivatives of orders $0\le i<d_{f,j}$, where

$$
d_{f,j}=
\begin{cases}
d_f-j-e_f & j<h_f,\\
d_f & j\ge h_f.
\end{cases}
$$

## What is proved for all labels

For **every** set of labels, $D_t$ is algebraic over $K(J_t)$. For a finite set, Lean proves the bound

$$
\operatorname{trdeg}_K D_t\le
\sum_{f\in t}\left(m_f d_f-\binom{h_f}{2}-e_f h_f\right).
$$

For example, the two sixth-power labels contribute at most $15+24=39$. The ordinary row lengths are $(5,4,6)$ and the alternating ones are $(8,7,9)$. The proof gives a bound for each step, even with other labels interspersed, provided the homogeneous companions of each label occur in increasing index order.

[JetOrbitTotals](../BinomialPowerSums/JetOrbitTotals.lean) proves the inequality. [JetOrbitSharp](../BinomialPowerSums/JetOrbitSharp.lean) embeds an actual basis in the prescribed tuple and proves algebraicity. [JetOrbitExact](../BinomialPowerSums/JetOrbitExact.lean) proves that the following assertions are equivalent for finite $t$.

1. The displayed bound is an equality.
2. The tuple $J_t$ is algebraically independent over $K$.
3. The tuple is a transcendence basis of $D_t/K$.
4. In a fixed injective ordering respecting the homogeneous indices, every successive increment is the prescribed length.

Indeed, the sum of the increments telescopes. A deficit in any one step forces a deficit in the total. For an infinite selection, equality of cardinals would be insufficient. Instead, the proof takes the basis given by the actual increments in the enumeration by pairs of label and companion indices. Each initial block is a prefix of its prescribed block. The basis inclusion proves algebraicity without a cardinality argument.

The remaining problem in Theorem 12.1 can therefore be stated as a **lower bound on the total transcendence degree for every finite selection**. The declarations `degreeSteps_iff_lower_bound` and `degreeSteps_iff_finiteJetIndependence` connect this formulation to the earlier proof of Theorem 1.5 from the derivative theorem.

## How the upper bound is obtained

Let $W$ be the span of $j$ preceding homogeneous solution columns for one label. The Wronskian identifies the first $d$ derivative observations with coordinates on the solution space after scalar extension. A nondegenerate invariant pairing $B$ has a unique matrix in these coordinates. Each differential automorphism fixes that matrix by uniqueness, hence its entries belong to $K$. This is the descent in [JetOrbitDescent](../BinomialPowerSums/JetOrbitDescent.lean).

Pairing a new column $x$ with a basis of $W$ gives $j$ independent linear equations over the earlier derivative field. These equations hold throughout the translate $x+W^\perp$. Suppose that $d-j$ of the coordinates are algebraically independent. Then they and the $j$ linear equations together determine every coordinate by an affine formula. Indeed, a linear dependence among these $d$ rows would give an affine relation among the selected coordinates or a dependence among the constraints. Consequently every polynomial equality over the earlier field satisfied at $x$ holds on that entire translate.

For even $r$ this would make $B(x+y,x+y)$ constant for $y\in W^\perp$. Substituting $y$ and $-y$ gives $B(y,y)=0$ throughout $W^\perp$. But $2j<d$, so this space is too large to be totally isotropic. This gives the additional loss of one in even exponent. The Lean proof separates the [linear constraints](../BinomialPowerSums/JetOrbitConstraint.lean), [elimination](../BinomialPowerSums/JetOrbitElimination.lean) and [quadratic obstruction](../BinomialPowerSums/JetOrbitUpper.lean).

The transfer to the actual Taylor solutions uses the equality of the preceding column field with the field of preceding scalar derivatives, after embedding both in the ambient solution field. For a larger collection, adjoining more predecessors can only reduce the increment. See [the field comparison](../BinomialPowerSums/JetOrbitColumnsBridge.lean), [the singleton bound](../BinomialPowerSums/JetOrbitColumnsDepth.lean) and [the comparison of predecessor fields](../BinomialPowerSums/JetOrbitPredecessors.lean).

## The pairing and the classical images

For every $r\ge2$ and both signs, the actual differential Galois group preserves a nondegenerate form satisfying

$$
B(y,x)=(-1)^r B(x,y).
$$

The proof starts with a signed reversal pairing on the tensor of the two moment arrays. For the reduced moment vector, choose a lift through the $r$-th power of the lowering operator. An error in the differential equation of this lift lies in its kernel and pairs to zero with the reduced vector. The resulting concomitant is constant, nonzero and invariant under field automorphisms. Simplicity and the longest block at zero give nondegeneracy and the sign. The signed result holds over $K$ itself. See [the concomitant](../BinomialPowerSums/SeedDualConcomitant.lean), [invariance](../BinomialPowerSums/SeedDualInvariant.lean) and [the image statements](../BinomialPowerSums/SeedClassical.lean).

**The alternating quartic.** At $T_4$ the deck involution of the quadratic cover has a one-dimensional negative eigenspace. This provides $g$ with $\operatorname{rank}(g-I)=1$. The unipotent elements act irreducibly by the long block at zero. Lean proves the full orthogonal group in dimension four, including the determinant $-1$ component. The [deck calculation](../BinomialPowerSums/SeedConifoldDeck.lean) is specific to this rank.

**The general group argument.** With irreducibility under the unipotents, one nonidentity rank-one variation suffices for both parities. In the symmetric case it gives a reflection. For two reflection normals $x,y$ of equal nonzero norm put $a=2B(y,x)/B(y,y)$. When $|a|\ge2$, the slope map

$$
t\longmapsto -\frac1{a+t}
$$

takes the open unit disk injectively into itself and omits zero. Starting at zero gives infinitely many slopes. The [specialization theorem](../BinomialPowerSums/OrthogonalField.lean) promotes infinitely many such reflections to the whole line. The proof clears the denominators in the images of the generators and extends the resulting involution to the field.

For pairs of normals of the same nonzero norm, $B(x,u^n y)$ is polynomial in $n$ for each unipotent $u$. If the line were missing, this polynomial would have to be constant. The exceptional normals would span a nonzero unipotent-stable space, hence the whole solution space. Constancy of the pairing on their orbits would then make the nonzero functional $B(x,-)$ invariant under all unipotents. Its kernel contradicts irreducibility in dimension greater than one. In dimension one a single nonzero normal suffices. [All normals](../BinomialPowerSums/OrthogonalAxes.lean) and [generation by reflections](../BinomialPowerSums/OrthogonalGeneration.lean) then give every isometry.

**A criterion in terms of a scalar equation.** Write a polynomial annihilator of minimal order $d$ as $\sum_{i=0}^d P_i(z)\partial^i$. The [critical equation criterion](../BinomialPowerSums/SeedClassicalCritical.lean) tests a point $c$ with

$$
P_d(c)=0,\qquad P_d'(c)\ne0,\qquad
P_{d-1}(c)+P_d'(c)\left(\frac{r-3}2-(d-1)\right)=0.
$$

Lean constructs the fixed Taylor solutions and the moved [half-integer](../BinomialPowerSums/SeedDualHalf.lean) or [logarithmic](../BinomialPowerSums/SeedDualLog.lean) solution. For $r\ge3$ this test alone suffices for the full image in the following ranges.

* Ordinary $r\le12$, $r+1=4p$ with $p$ prime, or $r\in\{18,20,26,28,44\}$. A further criterion applies when $d=pq$ with $p,q$ prime and both at most $r-2$.
* Alternating $r\le6$ or $r=2p$ with $p$ prime.

Outside these ranges there is also a criterion using irreducibility under the unipotents and rank-one variations taken together. The [mixed irreducibility lemma](../BinomialPowerSums/OrthogonalGenerators.lean) then proves irreducibility under the unipotents alone, using a nonidentity unipotent supplied by the origin. Verifying the critical equation and the necessary irreducibility uniformly remains open.

## When the lower bound is attained

For a single label with the full classical image, every homogeneous increment is exact. To see this, fix the preceding columns pointwise. In odd exponent, varying transvections give tangent directions spanning $W^\perp$. In even exponent, varying the normal of a reflection gives directions spanning $(W+\mathbb Cx)^\perp$. The inequality $2h<d$ holds in the even cases under consideration. Differentiating a putative relation along these rational curves and applying the Wronskian criterion kills its evaluated gradient. A nonzero relation of least degree is then impossible.

[JetOrbitStabilizer](../BinomialPowerSums/JetOrbitStabilizer.lean) and [JetOrbitWronskian](../BinomialPowerSums/JetOrbitWronskian.lean) prove the tangent and independence steps. [JetOrbitColumnsBasis](../BinomialPowerSums/JetOrbitColumnsBasis.lean) allows any linearly independent family of complex Taylor solutions of the homogeneous equation, with a separate starting derivative order for each member.

For $T_4$, the first three entries $T_4,T_4',T_4''$ form a [transcendence basis](../BinomialPowerSums/JetOrbitDepth.lean) of the seed derivative field, which thus has transcendence degree three. The projective derivative field has transcendence degree two. For the full two-companion field the bounds are four and seven. It remains to prove that the inhomogeneous companion contributes four further independent entries.

For the following four labels Lean determines the whole joint derivative field.

| Label | Prescribed lengths | Contribution |
| --- | --- | ---: |
| $F_3$ | $(2,2)$ | 4 |
| $F_4$ | $(2,3)$ | 5 |
| $F_5$ | $(4,4,4)$ | 12 |
| $T_3$ | $(2)$ | 2 |

The [23 initial jets](../BinomialPowerSums/JetExtensionPrescribed.lean) are jointly algebraically independent and generate this entire field. The calculation applies to each subcollection and every injective ordering of its companions. After separating the two cubic seed fields from the augmented quartic and fifth-power fields, the proof treats the secondary cubic solution using [two successive primitives](../BinomialPowerSums/JetExtensionFranel.lean).

The [mixture theorem](../BinomialPowerSums/JetExtensionMixtures.lean) calculates degrees from the ranks of the projected solution germs, including finite changes of representative. [JetExtensionGlobal](../BinomialPowerSums/JetExtensionGlobal.lean) places the four calculated labels first in an arbitrary larger family. It retains their prescribed lengths and uses actual relative degrees for the other labels.

## Repeated companion indices in Theorem 1.5

Over the differential field of all seeds, one can choose **any two distinct positive alternating indices** at each of arbitrarily many distinct exponents. In symbols, the only restrictions on the two indices are $0<j_r<k_r<\lfloor r/2\rfloor$. The same pair may recur at every exponent for which it is admissible.

More generally, to test a set of alternating positions, remove all exponents carrying at most two positions. Independence of the remaining positions suffices. The [extension theorem](../BinomialPowerSums/SignedComplete.lean) uses two prime-digit directions. If their determinant vanished identically, examining its coefficient of degree $p+2$ at sufficiently large primes would contradict a [strict binomial inequality](../BinomialPowerSums/SignedCompleteBound.lean). The [determinant argument](../BinomialPowerSums/SignedCompleteDeterminant.lean) has no large-exponent cutoff.

For the ordinary family, [single positions](../BinomialPowerSums/OrdinaryCompleteRows.lean) at exponents occurring only once can be removed from the independence test. At any three increasing exponents at least five, both indices $1,2$ can be taken simultaneously. This uses a [six-row calculation](../BinomialPowerSums/OrdinaryCompleteRectangle.lean) in which strict discrete convexity separates the three exponents.

Two finite consequences distinguish full independence from a lower bound.

* The [five ordinary spaces](../BinomialPowerSums/OrdinaryCompleteSpaces.lean) at $3\le r\le7$ contribute all fourteen independent entries.
* For both signs at $3\le r\le7$, [at least 24 of 25 entries](../BinomialPowerSums/OrdinaryCompleteSeven.lean) are independent. The one entry that may need to be discarded is the first positive alternating companion for one exponent in $\{4,5,6,7\}$. The proof does not assert that there is a relation among the 25.

[OrdinaryCompleteCross](../BinomialPowerSums/OrdinaryCompleteCross.lean) gives a further mixed family with at most one alternating omission. Arbitrary mixed collections with many overlapping intermediate positions remain open.

## Proposition 11.3 and reduction modulo primes

For either seed, let its minimal scalar connection be a subquotient of a finite-dimensional rational connection $D$. Fix a rational basis and apply the $b$-th iterate of $\theta-\theta^p$ to the basis vectors, with $\theta=z\nabla_{\partial_z}$. For every $b<r-1$ and all sufficiently large primes $p$, the image of some basis vector has a coordinate with a Laurent coefficient of $p$-adic norm one. This formulation uses the images of the basis vectors because the operator need not be linear over the rational function field before reduction. The sign convention gives the negative of Euler $p$-curvature after reduction. See [GeometricDegreePrimes](../BinomialPowerSums/GeometricDegreePrimes.lean).

The geometric calculation goes in the opposite direction. On a filtered cochain complex satisfying the stated Cartan identities, curvature raises the filtration modulo a boundary. Iterating $j+1$ times in degree $j$ gives a boundary. Lean also proves the square-zero statement on a [two-chart Čech–de Rham quotient](../BinomialPowerSums/GeometricDegreeCurve.lean) for two copies of a formally smooth affine chart with cyclic relative cotangent module, when the first overlap map is formally étale.

The unresolved comparison is stated in [GeometricDegreeFree](../BinomialPowerSums/GeometricDegreeFree.lean) as `FreeComparisonBelow (r-2)`. For each $0<j<r-2$ and each smooth separated quasi-compact scheme over $\mathbb Q(z)$, one must realize the Gauss–Manin connection on a free model admitting the comparison for arbitrarily large primes. The map to closed cochains must respect the connection modulo boundaries and detect divisibility by $p$ when the image is a boundary. The [free model construction](../BinomialPowerSums/GeometricDegreeModel.lean) and [filtered calculation](../BinomialPowerSums/GeometricDegreeFiltered.lean) establish the algebraic steps on either side.

This arithmetic route and the earlier [ramified monodromy route](formalization-seed-actions-2026-12-15.md) give separate sufficient conditions for sharp minimality. The full comparison in positive degree remains unproved.

## A checked example

The offset of three in the label constructors matters in computations. The following example specializes the joint upper bound to $F_6,T_6$ and was checked with the pinned toolchain.

```lean
import BinomialPowerSums.JetOrbitExact

open BinomialPowerSums.CompanionJets
open scoped RatFunc LaurentSeries Classical
attribute [local instance 2300] prescribedAlgebra

example : Algebra.trdeg (RatFunc ℂ)
    (jetField {Label.ordinary 3, Label.alternating 3}) ≤ 39 := by
  let s : Finset Label := {.ordinary 3, .alternating 3}
  have hs : ({Label.ordinary 3, Label.alternating 3} : Set Label) = ↑s := by
    ext x
    simp [s]
  rw [hs]
  refine (jetField_trdeg_le_prescribed (s : Set Label)).trans ?_
  have he : (∑ f : ↥(s : Set Label), f.val.contribution) = ∑ f ∈ s, f.contribution :=
    Finset.sum_coe_sort s Label.contribution
  rw [he, show s = insert (.ordinary 3) {.alternating 3} from rfl,
    Finset.sum_insert (by simp), Finset.sum_singleton]
  change ((15 + 24 : ℕ) : Cardinal) ≤ 39
  norm_num
```

## Verification

The [proof commit](https://github.com/KhaiHoanMath/binomial-power-sums/commit/25bcb48604c67aa12313c8774d9ebd93176a9a34) adds 140 modules and 102 checks to the [theorem index](../verification/MainResults.lean). It also exposes two existing subspace lemmas in [SeedJordanSummands](../BinomialPowerSums/SeedJordanSummands.lean). The manuscript and dependency revisions are unchanged.

| Check | Result |
| --- | --- |
| [Lean library and declaration audit](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49509646952) | 39,356 serialized entries across 1,792 project modules |
| [Continuation audit](../verification/ContinuationAudit.lean) | 17,592 serialized types and 17,494 bodies replayed across 827 modules |
| [Component builds](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49509646916) | All 44 component targets passed |
| [Boundary resolution](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49509646914) | 806 entries audited across 36 geometry modules, with 530 types and 524 bodies replayed across 21 modules |

The separate kernel check of the 140 new modules covered 2,593 declaration types and 2,551 bodies. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The hypotheses listed above are part of the Lean statements. See the [local verification commands](../README.md#verification).
