# Sharp seed orders, canonical solutions and mixed derivative fields

**15 December 2026** · [Theorem guide](revised-results.md) · [Manuscript](../paper/binomial-power-sums.pdf) · [Previous proof revision](formalization-relative-fields-2026-12-15.md)

## 1. The order and canonical criterion in Theorem 1.4

For every integer $r\ge 2$ the least homogeneous differential orders of the ordinary and normalized alternating seeds are

$$
\mu(F_r)=\left\lfloor\frac{(r+1)^2}{8}\right\rfloor,\qquad
\mu(T_r)=\left\lfloor\frac{r^2}{4}\right\rfloor.
$$

[SeedSharpOrders](../BinomialPowerSums/SeedSharpOrders.lean) proves both equalities over $\mathbb Q(z)$ and $\mathbb C(z)$. The lower bounds apply to every nonzero differential equation. The leading slot may vanish in a padded coefficient vector.

Write $b=\lfloor(r-2)/4\rfloor$. For either sign the rational formal Taylor solutions of **any** nonzero annihilator of seed order are exactly the linear combinations of the canonical companions indexed by $0\le j\le b$. [SeedSharpTaylor](../BinomialPowerSums/SeedSharpTaylor.lean) proves both directions and pads these coordinates to the full recurrence width. This discharges the general `SeedSolutionSpan` hypothesis. In particular, at exponent six exactly the first two canonical companions span the Taylor solutions.

For a rational representative $u$ of a nonzero solution germ, write its exact expansion as a combination of companions plus a polynomial $H$. Let $J$ be the largest index with nonzero coefficient. The order is $\mu$ if $H=0$ and $J\le b$, and $\mu+1$ in all other cases. Changing even one coefficient of an otherwise homogeneous representative raises its order by one.

[SeedSharpRepresentatives](../BinomialPowerSums/SeedSharpRepresentatives.lean) combines the unique expansion, the monic seed equation with rational right hand side, and the exact rational and complex orders. The two entry points accept any least recurrence with nonzero leading coefficient. The support formulation is equivalent to the statement with $J$ by `canonical_iff`.

### How the lower bound works

1. [Euler transfer](../BinomialPowerSums/CompanionBlocksEuler.lean) clears denominators and translates coefficient polynomials to put the Euler derivative before the shift. One operator works for all Taylor inputs. The alternating case also implements $z=-x^2$.
2. [Logarithmic evaluation](../BinomialPowerSums/SeedJetEvaluation.lean) represents multiplication by $x$ as a forward shift. The Euler derivative acts by $n+\partial_L$ on the coefficient of $x^n$, with $L$ the formal logarithm. The [relation module](../BinomialPowerSums/SeedJetRelations.lean) is saturated at $x=0$ and stable under the polynomial connection.
3. The [maximal minors](../BinomialPowerSums/SeedPropagationMinors.lean) of a basis of this module satisfy a line equation. The [grading argument](../BinomialPowerSums/SeedPropagationLine.lean) and normality of the signed cyclic shifts force the minors to be constant. Consequently [each coefficient of a polynomial relation](../BinomialPowerSums/SeedPropagationModule.lean) is itself a constant relation.
4. The [cyclic row](../BinomialPowerSums/SeedPropagationOperator.lean) of a flattened scalar operator vanishes if it annihilates the normalized product. Applying this row to every Bessel pair and restoring the factorials gives [the inclusion of the entire restored product space](../BinomialPowerSums/SeedSharpPropagation.lean) in the kernel.
5. The [indicial bound](../BinomialPowerSums/GeometricObstructionIndicial.lean) uses the first nonzero Euler row $q$. At index $n$ only the logarithmic coefficients below the multiplicity of $n$ in $q$ can be free. Their total number is at most $\deg q$. The previously proved dimensions of the restored spaces therefore give the required lower bounds. Equality identifies the full solution space and permits the Taylor classification.

The proof works with formal power series and polynomials in the logarithm throughout. It requires no assumption about the analytic monodromy group.

### Simplicity and irreducibility over both fields

A second [detection argument](../BinomialPowerSums/GeometricObstructionIndicialPropagation.lean) starts with any nonzero scalar product of a horizontal vector. Iterating the raising matrix to the top corner and applying the wrap matrix twice detects the distinguished coefficient. This gives [reverse propagation](../BinomialPowerSums/SeedSharpReverse.lean). Every nonzero restored solution has the same annihilating polynomial Euler operators.

[Composition of Euler operators](../BinomialPowerSums/SeedPropagationFactors.lean) turns this equality into a test for proper factors. A lower-order left factor has a kernel of dimension strictly smaller than the restored space. The right factor would thus kill some nonzero restored solution and hence the seed itself.

[SeedPropagationSeeds](../BinomialPowerSums/SeedPropagationSeeds.lean) proves simplicity over $\mathbb Q(z)$ for both derivative connections and for their actual least scalar modules. [SeedJetOrdered](../BinomialPowerSums/SeedJetOrdered.lean) gives the polynomial Euler factor test over ordered fields. [SeedJetComplex](../BinomialPowerSums/SeedJetComplex.lean) gives the complex test in the Bessel variable. This last statement excludes compositions of two nonzero polynomial Euler operators each of order below $\mu$ on the ordinary seed and the alternating pullback. [Descent](../BinomialPowerSums/SeedPropagationDescent.lean) proves the same exclusion for both original Taylor series, allowing arbitrary finite shift ranges. The operator order here is the maximum degree of its Euler symbols. This is the intermediate polynomial Euler form.

[ComplexSeedSimple](../BinomialPowerSums/ComplexSeedSimple.lean) proves simplicity of the actual Laurent derivative modules over $\mathbb C(z)$ and the unrestricted rational differential operator test. If $A$ and $B$ are nonzero operators over $\mathbb C(z)$ with both orders strictly less than $\mu(f)$, then $B(A(f))\ne0$. This excludes every proper factorization of a minimal operator. The derivative in $B$ acts on the full Laurent value of $A(f)$, including its coefficients.

To see the argument, take a nonzero vector in the [span of the first $\mu$ derivatives](../BinomialPowerSums/ComplexSeedSpan.lean). [Clear its denominators](../BinomialPowerSums/ComplexSeedEuler.lean), preserving the value up to a nonzero scalar. Any dependence among the first $\mu$ derivatives of that scaled vector would give a second Euler row, contradicting the polynomial test. [Removing the scaling](../BinomialPowerSums/ComplexSeedCyclic.lean) preserves independence by the Leibniz rule. Thus every nonzero vector generates the full module.

[The complex kernel theorem](../BinomialPowerSums/SeedJetFullKernel.lean) identifies the entire formal logarithmic kernel with the restored product space when the order bound is attained. The ordinary Taylor part and the even, log-free alternating part after descent give exactly the complex spans of the indicated companions.

The full classical differential Galois groups for arbitrary $r$ are still open in Lean. The earlier explicit group results are unchanged.

## 2. Two ordinary companions at each positive index

At each $j=n+1>0$, choose $3\le P_n<Q_n$. The two ordinary series with exponent $P_n,Q_n$ and companion index $j$ are jointly algebraically independent as $n$ varies, over the field generated by **all derivatives** of the seeds of both signs at exponents at least three. There is no upper bound on these positive indices. Keeping $P,Q$ constant gives two complete infinite ordinary families.

[The variable-pair theorem](../BinomialPowerSums/CompanionBlocksRotatingInfinite.lean) also admits individually chosen positive companions at distinct ordinary exponents $r_i\ge 3$ with indices $d_i$. Each $r_i$ must avoid $P_0,Q_0$. At levels $n+1$ with some $d_i=n+1$, every $r_i$ with $d_i\le n+1$ must avoid $P_n,Q_n$. These are the [compatibility conditions](../BinomialPowerSums/CompanionBlocksRotatingCompatible.lean).

For two fixed exponents $p<q$, the first differentiation rule sends a relative coordinate $x$ to a harmonic series $u$ and $u$ to $q-p$. The combination $2(q-p)x-u^2$ is invariant under that operation. A second operation detects it. This [correction](../BinomialPowerSums/CompanionBlocksCorrection.lean) supplies the extra independent direction used in the proof.

### Adding alternating companions

[Mixed families](../BinomialPowerSums/CompanionBlocksRotatingAll.lean) allow up to six individually prescribed alternating exponents with admissible indices. [Separated batches](../BinomialPowerSums/CompanionBlocksSignedBatches.lean) give an infinite alternative. After an initial batch of size at most six, each new batch starts beyond a proved cutoff depending on the earlier count, the last exponent, and the new batch size. There is no extra spacing condition inside a batch. When the indices are bounded, the theorem also allows two more alternating exponents at each of a family of distinct higher admissible indices.

[The germ theorem](../BinomialPowerSums/CompanionBlocksGerms.lean) treats arbitrary finite rational families in the span of this joint collection together with all labeled seed values. Algebraic independence is equivalent to linear independence of the germs. The value field is rational of degree the germ rank. Inclusions and relative transcendence degrees are determined by the corresponding spans and rank differences. These statements concern the series values.

Theorem 1.5 still requires arbitrary simultaneous prescribed intermediate indices, including larger collections with no separation or compatibility hypotheses.

## 3. Theorem 12.1 for quartic and fifth-power mixtures

Let the given series have coefficients $u_i+v_i$, with $u_i$ and $v_i$ arbitrary rational representatives of ordinary fourth- and fifth-power recurrence germs, respectively. The families may be dependent. Either projection can be zero. Finite initial changes are allowed.

[Separation](../BinomialPowerSums/FifthDerivativeSeparation.lean) recovers both projected derivative fields from the sums alone. Apply the common quartic equation to a sum. Modulo the ground field this isolates a nonzero vector in the rank-four fifth-power connection. The vectors whose evaluations belong to the generated field form a stable submodule. Simplicity gives all four coordinates, and the connection recovers every subsequent derivative. Subtraction now recovers the quartic summand. The proof also handles a zero germ directly and allows arbitrary index types.

For a finite family write $d_4,d_5$ for the two projected rational germ ranks. Put $e=1$ if the quartic projection spans the quartic seed and $e=0$ otherwise. The field generated by all derivatives over $\mathbb C(z)$ is purely transcendental of degree

$$
D=3d_4-e+4d_5.
$$

[Relative independence](../BinomialPowerSums/QuarticFifthSpans.lean) holds for independent fifth-power germs, with four consecutive derivatives per row starting at any chosen orders, over the full ordinary quartic derivative field. [Rational coordinates](../BinomialPowerSums/QuarticFifthMixtures.lean) then give the formula.

For every injective ordering, compute $D$ on the prefixes before and through row $i$. Their difference $s_i$ is the exact relative transcendence degree of that step. The [successive basis theorem](../BinomialPowerSums/QuarticFifthMixtureTower.lean) uses only the first $s_i$ derivatives of the **observed sum**, starting with derivative zero. The union of these blocks is a transcendence basis of the complete derivative field. This includes interleaved unmixed lists by setting the unused projection equal to zero.

General simultaneous higher-exponent derivative bases and relative degrees remain open.

## 4. Projective models and local obstructions in Proposition 11.3

The [geometric application](../geometry/BoundaryStrata/SeedProjectiveFiltration.lean) uses rational simplicity to realize each full seed connection and each least scalar module as a horizontal subquotient of a **single** smooth projective middle cohomology group. The realizing model has relative dimension $m$, the cohomological degree. The bound is $0\le m\le r-2$, sharpened to $1\le m\le r-2$ for $r\ge3$. This includes the projective embedding over the original parameter field.

The [residue condition](../BinomialPowerSums/GeometricObstruction.lean) uses a bounded set of vectors absorbing all vectors after multiplication by powers of the parameter. A polynomial in the Euler connection, with zero root of multiplicity $b$ and all other roots nonintegral, sends that set into its parameter multiple. The [sharp local results](../BinomialPowerSums/GeometricObstructionSharp.lean) give least such $b$ equal to three and four for the ordinary quartic and fifth-power scalar modules, respectively.

[Indicial divisibility](../BinomialPowerSums/GeometricObstructionIndicialSeeds.lean) treats every exponent and both signs. [The multiplicity theorem](../BinomialPowerSums/GeometricObstructionIndicialExact.lean) gives multiplicity exactly $r-1$ at zero for a rational Euler equation within the sharp order bound with nonzero initial row. For both seeds, [logarithmic transfer](../BinomialPowerSums/GeometricObstructionTransfer.lean) forces $b\ge r-1$ on any ambient connection satisfying this residue condition and containing the scalar equation as a horizontal subquotient.

[Formal monodromy](../BinomialPowerSums/GeometricObstructionLongBlock.lean) constructs a block of length $r-1$ on the actual scalar quotient for **every** rational equation of either seed. The formal turn fixes $\mathbb C((z))$ and sends the logarithm $L$ to $L+1$. The alternating construction descends to the original variable.

[SeedSharpMiddle](../BinomialPowerSums/SeedSharpMiddle.lean) isolates one sufficient comparison. For each smooth separated quasi-compact model and each $0<j<r-2$, its degree-$j$ Gauss–Manin connection should admit the normalized residue bound for some $b\le j+1$. This would contradict $r-1\le b$. Degree zero has already been excluded for $r\ge3$. The geometric theorem `seed_sharp_of_residue_bound` concludes both projective realization in degree $r-2$ and minimality among smooth realizations under precisely this additional hypothesis. For $r=2,3$ the comparison is vacuous and `seed_sharp_small` gives the result unconditionally. The positive-degree comparison remains open.

### Which compactification occurs?

For $n=r-2\ge0$ the results `ordinary_minimal_affine` and `alternating_minimal_affine` put the entire least scalar modules on the specified smooth **affine** torus hypersurfaces, in degree $n$, without a monodromy hypothesis. Indeed, simplicity lets the residue argument apply to the whole module. The ambient torus alternative is scalar and would give a degree-zero realization, impossible for $n>0$.

At $n=0$, [SeedCentralNonscalar](../BinomialPowerSums/SeedCentralNonscalar.lean) handles the rank-one exception. A subquotient of the coefficient connection would force the series to belong to $\mathbb Q(z)$, since Laurent constants are rational. Writing the central binomial series as $A/B$ gives $(1-4z)A^2=B^2$, contradicting the parity of the degrees.

Under the positive-degree residue comparison, `ordinary_minimal_on_resolution` and `alternating_minimal_on_resolution` prove the precise projective assertion for these exponents. A boundary stratum would realize the module in a smaller smooth degree. Excluding this alternative places it on the chosen smooth projective resolution of the original hypersurface, with its dimension and minimal degree both equal to $n$. All four statements are in [SeedProjectiveFiltration](../geometry/BoundaryStrata/SeedProjectiveFiltration.lean).

### The geometric input in the literature

Theorem 14.3 in [Katz, *Publ. Math. IHÉS* **39** (1970), pp. 230–231](https://www.numdam.org/item/PMIHES_1970__39__175_0.pdf#page=57)
gives Deligne's local monodromy bound for smooth open varieties. The number of nonzero logarithmic Hodge terms in degree $j$ is at most $j+1$. Turning this estimate into the rational residue statement used here is an outstanding formalization step. The [monodromy audit](middle-degree-monodromy-audit-2026-12-14.md) compares the two formulations.

## Checking the statements

The [checked proof revision](https://github.com/KhaiHoanMath/binomial-power-sums/tree/2a4c6b56d8592f8462d9d03964e83aa73e0dd2d8) uses Lean 4.33.1. All three GitHub Actions workflows passed on this revision.

| Check | Verified scope |
| --- | --- |
| [Main project](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49476208600) | The full build and manuscript entry points passed. The axiom audit covered 32,951 serialized entries in 1,437 project modules. |
| [Continuation kernel replay](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49476208600/job/152308436815) | The kernel rechecked 11,187 declaration types and 11,155 bodies across 472 continuation modules. |
| [Geometry](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49476208663) | The axiom audit covered 806 entries in 36 geometry modules. The kernel rechecked 530 types and 524 bodies in the 21 modules targeted by the geometry audit. |
| [Individual components](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49476208621) | All 30 component builds passed with warnings treated as errors. |

A separate local replay restricted to the 73 new core modules checked 1,459 declaration types and 1,450 bodies. These entries are included in the continuation totals. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. These audits check dependencies. The hypotheses in a theorem's statement still matter, particularly the geometric comparison above.

The [manuscript entry points](../verification/MainResults.lean) list the public results. The [core audit](../verification/ContinuationAudit.lean) and [geometry audit](../geometry/Audit.lean) inspect serialized declarations and their axiom dependencies. The geometry development uses its own Lake environment. See the [build instructions](../README.md) and [geometry guide](../geometry/README.md).

### Using the results in Lean

At exponent six the two recurrence widths are three. The differential orders are six and nine. The homogeneous Taylor spans have dimension two in both cases. The last example uses the ordinary derivation on $\mathbb C(z)$ supplied by the project.

```lean
import BinomialPowerSums.ComplexSeedSimple
import BinomialPowerSums.SeedSharpRepresentatives

open BinomialPowerSums BinomialPowerSums.DifferentialBound BinomialPowerSums.SeedSharp
  BinomialPowerSums.Companions
open scoped RatFunc Classical
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter

example : IsLeast {k | HasComplexOrderAtMost k (signedPrimary 6)} 9 :=
  alternating_least_complex 6 (by decide)

example : IsLeast {k | HasComplexOrderAtMost k (primary 6)} 6 :=
  ordinary_least_complex 6 (by decide)

example (R : Fin 10 → RatFunc ℚ) (h : ∃ i,R i ≠ 0)
    (ha : RationalOperatorAnnihilates R (signedPrimary 6)) :
    SeedSolutionSpan (fun j : Fin 3 => alternatingCompanion 6 j.val) R 1 :=
  alternating_seedSolutionSpan (r := 6) (by decide) R h ha (by decide)

example : (ComplexSeed.moduleOf (ComplexSeed.alternating_least 12 (by decide))).Simple :=
  ComplexSeed.alternating_simple 12 (by decide)
```
