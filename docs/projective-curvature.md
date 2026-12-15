# Proposition 11.3. Sharp middle degree for both binomial seeds

Let $K=\mathbb Q(z)$, let $r=n+2$ with $n\ge 0$, and let $M$ be the monic minimal differential operator of the ordinary or normalized alternating seed. Write $E=\mathcal D/\mathcal D M$, where $\mathcal D=K[\partial_z]$ is the ring of differential operators.

**The least cohomological degree of $E$ is $n$.** More precisely, $E$ is a horizontal subquotient of $H^n_{\mathrm{dR}}(\bar V/K)$ for a smooth projective compactification of the actual hypersurface $V$ of the seed. No smooth $K$-variety realizes $E$ in a smaller nonnegative degree. The assertion includes $r=2$.

[Proof revision](https://github.com/KhaiHoanMath/binomial-power-sums/tree/4c395411340a2d0560b693019e54940a43239cc8) · [Manuscript, §11](../paper/binomial-power-sums.tex) · [Geometric theorems](../geometry/BoundaryStrata/SeedSharpProjective.lean) · [Theorem index](../verification/MainResults.lean)

To specify $V$, write $u=(u_1,\ldots,u_{r-1})$ for the torus coordinates and put $A(u)=\prod_i(1+u_i)$. The two equations, in the original variable $z$, are

$$
\begin{aligned}
V_F&:\quad 1-z\big(A(u)+A(u^{-1})\big)=0,\\
V_T&:\quad 1+z\big(A(u)-A(u^{-1})\big)^2=0.
\end{aligned}
$$

In the signed case the plus sign comes from $Q^2=-(A(u)-A(u^{-1}))^2$ in the manuscript. The [smoothness and integrality proof](../geometry/BoundaryStrata/TorusHypersurfaceSmooth.lean) works over $K$ and allows an extension of the constant field inside the function field.

## Reading the Lean statements

All names below have prefix `BinomialPowerSums`. Each link points to the declaration at the checked revision.

| Declaration | Statement |
| --- | --- |
| [TorusProjectiveDegree.ordinary_middle](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/geometry/BoundaryStrata/SeedSharpProjective.lean#L104) | For each $n$, the unique monic equation of order $\lfloor(n+3)^2/8\rfloor$ gives the claimed occurrence on the ordinary resolution and the least smooth degree $n$. |
| [TorusProjectiveDegree.alternating_middle](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/geometry/BoundaryStrata/SeedSharpProjective.lean#L121) | The same conclusions hold for the alternating resolution and order $\lfloor(n+2)^2/4\rfloor$. |
| [TorusProjectiveDegree.seed_least_degrees](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/geometry/BoundaryStrata/SeedSharpProjective.lean#L32) | For any least operator of either sign with nonzero leading coefficient, the least smooth and projective degrees are both $r-2$. |
| [KatzProjective.curvature](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/BinomialPowerSums/KatzProjectiveCurvature.lean#L62) | For a smooth closed subscheme of finite projective space over $K$, the Gauss–Manin connection in any degree $j\ge0$ satisfies the arithmetic curvature bound with exponent $j+1$. |
| [AffineComparison.projective_curvature_below](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/BinomialPowerSums/KatzProjectiveCurvature.lean#L68) | The comparison used by projective descent holds for every cutoff, with no geometric estimate left as a hypothesis. |
| [KatzProjective.common_lattices](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/BinomialPowerSums/KatzProjectiveLattice.lean#L89) | One coefficient order works for all degrees of the embedded smooth projective variety. In each degree the lattice is finitely generated over that order, spans the rational cohomology and is stable under the Euler connection. |
| [Katz.gauss_manin_nilpotence](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/BinomialPowerSums/KatzProjectiveNilpotence.lean#L54) | In each degree $j$ one free model has Euler $p$-curvature killed by the power $j+1$ at every prime. |
| [Katz.smooth_simple_nilpotence](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/geometry/BoundaryStrata/SeedSharpEuler.lean#L28) | The same conclusion holds for any simple horizontal subquotient in smooth degree $j$, including on open varieties. |
| [TorusProjectiveDegree.seed_exact_curvature](https://github.com/KhaiHoanMath/binomial-power-sums/blob/4c395411340a2d0560b693019e54940a43239cc8/geometry/BoundaryStrata/SeedSharpEuler.lean#L38) | In a single free model of either minimal seed module the index is exactly $r-1$ for every sufficiently large prime. |

The notion of [smooth realization](../BinomialPowerSums/MiddleConstituent.lean) ranges over smooth separated quasi-compact schemes over $K$. A [horizontal subquotient](../BinomialPowerSums/GeometricExtensions.lean) is given by a connection-stable subspace and a surjective horizontal linear map to $E$. The [scalar operator quotient](../BinomialPowerSums/MinimalOperatorQuotient.lean) is the quotient by the image of right multiplication by $M$, hence by the left ideal $\mathcal D M$. The [least-order calculation](../BinomialPowerSums/SeedSharpOrders.lean) and [uniqueness of the monic relation](../BinomialPowerSums/MinimalDifferentialModule.lean) identify the operators in the first two rows.

## Why the degree is forced

One estimate suffices on the projective side. Put $\theta=z\partial_z$ and $T=\nabla_\theta$. With the sign convention of the obstruction argument, put $\psi_p=T-T^p$. The power denotes iteration of an additive map. In characteristic $p$, $\theta^p=\theta$ and $\psi_p$ is the negative of the usual Euler $p$-curvature.

For a connection on $W$, the [arithmetic test](../BinomialPowerSums/GeometricDegreeArithmetic.lean) for exponent $b$ requires a single sequence of primes $p_i\to\infty$. For every $v\in W$, $K$-linear functional $f\colon W\to K$, $m\in\mathbb Z$ and $\mathbb Q$-linear map $\phi\colon\mathbb C\to\mathbb Q$, one must have

$$
\left|\phi\left([z^m]f\left(\psi_{p_i}^{\,b}v\right)\right)\right|_{p_i}<1
$$

for all sufficiently large $i$. The threshold may depend on $v,f,m,\phi$. Here $[z^m]$ is taken in the Laurent expansion at zero.

1. For the minimal operator of either seed, the [ramified logarithmic calculation](../BinomialPowerSums/SeedRamifiedClassification.lean) gives a nilpotent residue of index $r-1$ after suitable ramification at zero. For the alternating seed with $r\ge4$ one takes even ramification degree. The [residue obstruction](../BinomialPowerSums/GeometricDegreeResidue.lean) implies $r-1\le b$ whenever a connection passing the arithmetic test contains this seed as a horizontal subquotient.
2. A smooth realization in degree $d$ gives a smooth projective realization in some degree $j\le d$. The [affine descent](../BinomialPowerSums/ComparisonDescent.lean) uses simplicity and the horizontal Mayer–Vietoris sequence. [Projective descent](../geometry/BoundaryStrata/ProjectiveDescent.lean) then uses a resolved compactification of the resulting integral affine chart and the horizontal residues on its boundary.
3. The projective bound below gives $b=j+1$. Consequently $r-1\le j+1\le d+1$.

The key point in step 1 is that no choice of local solutions on the ambient variety is needed. First pass the arithmetic test to the subquotient. In a logarithmic frame on a ramified cover of the seed, let $N$ be the endomorphism induced by $T$ on the zeroth graded piece. For $p$ at least the nilpotence index, $N^p=0$. Thus $\psi_p^b$ induces the fixed endomorphism $N^b$ there. The [leading-coefficient argument](../BinomialPowerSums/GeometricDegreeResidue.lean) transfers the test through the Laurent change of frame. A fixed nonzero rational number is a unit at all but finitely many primes. Applying rational linear projections to the constant complex coefficients therefore forces the tested leading terms to vanish. The resulting residue bound gives the inequality in step 1.

For occurrence on the specified compactification, start with the [actual affine seed period](../geometry/BoundaryStrata/SeedProjectiveFiltration.lean) in degree $n$ on $V$. A contribution from the boundary would realize the same simple constituent in smaller smooth degree. The lower bound excludes this, so the constituent occurs on the compactification itself. Lean resolves a projective closure and preserves the entire original open. The manuscript uses a closure in a product of projective lines. Both constructions keep the original parameter field, including the constants of the alternating hypersurface.

## The projective estimate

In [*Nilpotent connections and the monodromy theorem*](https://web.math.princeton.edu/~nmk/old/nilpconn.pdf), Theorem (10.0), Katz bounds the exponent under local freeness hypotheses by the number of nonzero Hodge terms of total degree $j$. There are at most $j+1$ such terms. In §11 the manuscript invokes Deligne’s open local monodromy theorem, stated as Theorem (14.3) in Katz. The Lean proof constructs the arithmetic estimate with exponent $j+1$ directly and avoids the comparison of analytic and formal monodromy.

### The action on cochains

Pull back the coordinate opens of projective space. For an intersection indexed by a nonempty set $I$, write $a=|I|-1$. A total cochain of degree $j$ has an entry of form degree $j-a$ there. Negative form degrees give zero. The differential is

$$
d_{\mathrm{tot}}=\delta_{\mathrm{Cech}}+(-1)^a d_{\mathrm{dR}}.
$$

The [augmentation](../BinomialPowerSums/KatzCechQuasiIso.lean) is a quasi-isomorphism of sheaf complexes. The [acyclicity of the terms](../BinomialPowerSums/KatzAbsoluteCells.lean) and the [comparison on global cochains](../BinomialPowerSums/KatzAbsoluteComparison.lean) identify ordinary cohomology of the total complex with de Rham hypercohomology, respecting scalars and the Katz–Oda boundary.

Choose a lift of $\partial_z$ on each intersection. On a single chart the defect of the spatial splitting under the absolute differential is $dz$ wedged with the Lie derivative. On overlaps one must also account for the difference of the two splittings. The [absolute cocycle formula](../BinomialPowerSums/KatzCartanRowsDiff.lean) gives precisely this correction. For the entry indexed by $I$, each nonzero correction uses the restriction of an entry indexed by a face $I\setminus\{i\}$. In particular its input has strictly smaller Čech degree. After [removing the shift and multiplying by $z$](../BinomialPowerSums/KatzIntegralLift.lean), the resulting integral operator induces the actual Euler connection on [classes of cycles](../BinomialPowerSums/KatzProjectiveCycles.lean).

### Simultaneous integral lifts

By an order we mean a finitely generated $\mathbb Z$-subalgebra of $K$. Use an order $S$ containing $z$ and stable under differentiation. It can be chosen so that $(\theta-\theta^p)S\subset pS$ for every prime $p$. Given any finite list of rational functions, the [restricted order theorem](../BinomialPowerSums/KatzIntegralEuler.lean) constructs such an $S$ containing them. It first proves the congruence for $z$ and then extends it to sums, products and inverses of elements made invertible in the order. In a chart with coordinate algebra $A$, use the subalgebra $A_S$ generated by the coordinate ratios and the [lattice of forms](../BinomialPowerSums/KatzOrderForms.lean) generated by their differential wedges.

The lift $P$ of $\theta$ gives a discrepancy $P-P^p$ on functions. Its failure to satisfy Leibniz is a multiple of $p$, since every intermediate binomial coefficient is divisible by $p$. To obtain vertical derivations simultaneously, consider the sequence of discrepancies modulo the $A$-submodule of sequences which belong to $pA_S$ at each prime once the admissible order is sufficiently large. In this quotient the discrepancy is a genuine $K$-derivation. [Projectivity of the cotangent module](../BinomialPowerSums/KatzCartanLift.lean) lifts it to a sequence of derivations. Checking the congruence on finitely many generators gives [one order for all primes](../BinomialPowerSums/KatzCartanVertical.lean).

For the resulting vertical field $V_p$, the [integral Cartan formula](../BinomialPowerSums/KatzCartanIntegral.lean) identifies the local curvature modulo $p$ with $d\iota_{V_p}+\iota_{V_p}d$. For a form closed modulo $p$ this gives a boundary modulo $p$ in positive form degree and zero modulo $p$ in form degree zero.

### Two filtrations

**Čech degree gives the exponent.** Start with a closed integral representative. Suppose all entries of Čech degree below $a$ are divisible by $p$. In degree $a$ the form is closed modulo $p$, and the correction terms of the action vanish modulo $p$. Cartan's formula gives an integral primitive there. Subtract its total boundary, with the sign $(-1)^a$, after applying $\psi_p$. The new representative is still closed and is divisible by $p$ through degree $a$. The [triangular calculation](../BinomialPowerSums/KatzIntegralColumns.lean) and [signed lifting argument](../BinomialPowerSums/KatzIntegralDiagonal.lean) give divisibility in all degrees after $j+1$ steps. More precisely, if $\Psi_p$ is the cochain operator inducing $\psi_p$ on rational classes and $x_0$ is the original cocycle, the construction gives

$$
x_{a+1}=\Psi_p x_a-d_{\mathrm{tot}}y_a\quad(0\le a\le j),
\qquad x_{j+1}=pw.
$$

Since $x_{j+1}$ is closed, $p\,d_{\mathrm{tot}}w=0$. The next cochain group is torsion-free, so $w$ is itself a cocycle. Passing to rational cohomology at each step gives $\psi_p^{\,j+1}[x_0]=p[w]$. This [argument on representatives](../BinomialPowerSums/KatzIntegralFiltration.lean) only needs the operator to preserve cycles and induce the stated action on their rational classes.

**Form degree gives finite generation.** In the other filtration the leading differential is the Čech differential. In the complex for a twist, the Čech differential preserves the exponent vector of a Laurent monomial. For a vector having both a negative and a nonnegative entry, [coning from a nonnegative coordinate](../BinomialPowerSums/KatzTwistPrimitive.lean) contracts the corresponding summand. At fixed total weight, only finitely many vectors have all entries negative or all entries nonnegative. Thus every class has a representative in a [finite module of cochains](../BinomialPowerSums/KatzTwistFinite.lean). A surjection from a finite sum of twists reduces finiteness in degree $a$ to finiteness for its kernel in degree $a+1$. The [argument by successive kernels](../BinomialPowerSums/KatzCoherentFinite.lean) terminates because the cover is finite. The [integral form rows](../BinomialPowerSums/KatzOrderUniform.lean) satisfy these hypotheses. Filtering the projected cycles by their first possible form degree gives a [finitely generated image](../BinomialPowerSums/KatzIntegralRows.lean).

Thus for each fixed class $v$ one obtains a finitely generated $S$-module containing the divided iterates $\psi_p^{j+1}v/p$ for every prime. This is enough for the [coefficient test](../BinomialPowerSums/KatzIntegralBound.lean). The argument does not require injectivity of any reduction map on de Rham cohomology.

## A common free model and exact nilpotence

The [stronger integral argument](../BinomialPowerSums/KatzProjectiveLattice.lean) fixes one coefficient order $S$ for the variety, independently of the prime, the degree and the class. For each $j$ let $L_j$ be the image of the integral degree-$j$ cycles. It is finitely generated over $S$, stable under $T$, and satisfies

$$
(T-T^p)^{j+1}L_j\subseteq pL_j
$$

for every prime $p$. To see that $L_j$ spans the entire rational cohomology group, [clear denominators](../BinomialPowerSums/KatzIntegralClear.lean) on the finitely many faces of a rational cocycle. The product of the denominators is a nonzero scalar in $S$. Multiplication by it commutes with the differential, and injectivity on cochains preserves closedness. Finite dimensionality over $K$ follows.

In each fixed degree, choose a rational basis inside $L_j$. Enlarge $S$ to a restricted order $S'$ containing $z^{-1}$ and all coordinates of finitely many generators of $L_j$. The [basis lattice](../BinomialPowerSums/KatzFreeLattice.lean) $L'$ over $S'$ is stable under $T$. Divisibility holds on its basis vectors, and linearity of the curvature modulo $p$ extends it to $L'$. The [integral and reduced bases](../BinomialPowerSums/KatzReductionBasis.lean) identify the reduction with a free module over $S'/pS'$. Only [finitely many primes](../BinomialPowerSums/KatzReductionPrimes.lean) give the zero ring.

Write $\bar T$ for the induced additive operator on $L'/pL'$. The [reduction theorem](../BinomialPowerSums/KatzReduction.lean) checks its Leibniz rule and constructs the conventional Euler $p$-curvature as a linear endomorphism

$$
C_p=\bar T^{\,p}-\bar T,\qquad C_p^{\,j+1}=0.
$$

Here the quotient is the reduction of a lattice in the rational connection. The argument does not identify it with the cohomology of a particular special fibre. [Horizontal subquotients](../BinomialPowerSums/KatzLatticeSubquotient.lean) inherit the bound by intersecting with the stable subspace and projecting. In the intersection step, $pw$ in a rational subspace implies $w$ belongs to it.

**Sharpness for the seeds.** For either minimal seed equation the [exact index theorem](../geometry/BoundaryStrata/SeedSharpEuler.lean) gives a single free model satisfying, for all sufficiently large primes,

$$
C_p^{\,r-1}=0,\qquad C_p^{\,r-2}\ne 0.
$$

Indeed, vanishing of $C_p^{r-2}$ at unboundedly many primes would give the arithmetic test with $b=r-2$ by the [matrix criterion](../BinomialPowerSums/GeometricDegreePrimes.lean). This contradicts the block of length $r-1$. The [formal implication](../BinomialPowerSums/KatzSharpCurvature.lean) uses the same basis throughout. More generally, [Katz.sharp_of_seed](../BinomialPowerSums/KatzProjectiveNilpotence.lean) proves the exact index for any connection realized in projective degree $r-2$ that contains the seed as a horizontal subquotient. In particular this applies to the entire middle cohomology of each chosen resolution. At $r=2$ the nonvanishing assertion concerns the identity endomorphism.

<details>
<summary>Lean application to the entire cohomology group</summary>

The hypothesis `hs` places the seed in the indicated cohomology group. For the two resolutions, it is supplied by `ordinary_sharp_on_resolution` or `alternating_sharp_on_resolution`, and the embedding is given by [resolved_projective_embedding](../geometry/BoundaryStrata/TorusProjectiveDegree.lean). The last line realizes the whole group as a subquotient of itself.

```lean
import BinomialPowerSums.KatzProjectiveNilpotence

namespace BinomialPowerSums
open AlgebraicGeometry CategoryTheory ProjectivePolynomialChart
open ParameterCotangent PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods

noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
local notation "K" => RatFunc ℚ

example {r μ : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    {Y : Scheme.{0}} (p : Y ⟶ Spec (.of K)) [Smooth p]
    {N : ℕ} (e : Y ⟶ projectiveSpace (Option (Fin N)) K) [IsClosedImmersion e]
    (he : e ≫ structureMap (Option (Fin N)) K = p)
    (hs : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p ((r-2 : ℕ) : ℤ))) :
    Katz.ExactIndex (gaussManinConnection p ((r-2 : ℕ) : ℤ)) (r-1) := by
  apply Katz.sharp_of_seed hr hu hμ hM hl _ hs
  exact ⟨Y, p, inferInstance, N, e, inferInstance, he, .refl _⟩

end
end BinomialPowerSums
```

This example can be checked independently after the root build by saving the block as `Example.lean` and running `lake env lean -DwarningAsError=true Example.lean`.

</details>

## A worked example at a small prime

This example illustrates the sign convention independently of the formal argument. For the [alternating cubic](../BinomialPowerSums/MiddleDescentExplicit.lean), the equation is

$$
z(1-27z)y''+(1-54z)y'-6y=0.
$$

Take the cyclic basis $e_0=[1]$, $e_1=[\theta]$. On columns, $T=\theta+A$ with

$$
A=\begin{pmatrix}
0 & 6z/(1-27z)\\
1 & 27z/(1-27z)
\end{pmatrix}.
$$

Reduce modulo $5$. Set $G_0=I$ and compute $G_{k+1}=zG_k'+AG_k$. The columns of $G_k$ record $T^k$ applied to the basis vectors. For a short computation put $u=z/(1-2z)$. Then $\theta u=u(1+2u)$ and the second column of $A$ is $(u,2u)^{\mathsf T}$. The recurrence now works entirely in $\mathbb F_5[u]$. It gives

$$
G_5-G_1=(1+2u)^2\begin{pmatrix}u\\-1-3u\end{pmatrix}
\begin{pmatrix}1+3u&u\end{pmatrix}.
$$

Substitution back into $\mathbb F_5(z)$ yields

$$
G_5-G_1=
\frac{1}{(1-2z)^4}
\begin{pmatrix}z\\-z-1\end{pmatrix}
\begin{pmatrix}z+1&z\end{pmatrix}.
$$

This matrix is nonzero. The row annihilates the column, so the square is zero. The index is $2=r-1$. For example, at $z=1$ the matrix has rows $(2,1)$ and $(1,3)$ in $\mathbb F_5$. The term $zG_k'$ in the recurrence is essential. Ordinary matrix powering of $A$ alone would miss it.

## Verification

The [first proof commit](https://github.com/KhaiHoanMath/binomial-power-sums/commit/0d4d49870964ad478085c2a23bc924f68682f49a) proves Proposition 11.3 using the coefficient test. The [checked revision](https://github.com/KhaiHoanMath/binomial-power-sums/tree/4c395411340a2d0560b693019e54940a43239cc8) adds the common lattices, the free reductions and the exact index. Both use Lean 4.33.1.

| GitHub Actions run on `4c395411340a` | Result |
| --- | --- |
| [Verify Lean](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49558309310) | Passed. The audit covered 45,496 serialized entries in 2,105 project modules. The continuation replay checked 23,732 declaration types and 23,466 bodies in 1,140 modules. |
| [Verify main-result components](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49558308819) | All 55 component builds passed, including `KatzProjectiveCurvature` and `KatzProjectiveNilpotence`. |
| [Verify boundary resolution](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49558308885) | Passed. The audit covered 833 entries in 39 geometry modules and replayed 557 types and 551 bodies in 24 modules. |

The replay counts are subsets of the corresponding audits. The [geometry audit](../geometry/Audit.lean) checks both middle-degree theorems, the least degrees, the bound for simple constituents and the exact index. Their only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [root build](../README.md#verification) and [geometry build](../geometry/README.md#verification) give the commands to reproduce the checks.
