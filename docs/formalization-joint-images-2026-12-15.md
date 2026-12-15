# Classical images and the derivative basis for both families

The [proof revision](https://github.com/KhaiHoanMath/binomial-power-sums/tree/339c15b720f886337b9ea4445bbac174982576fa) proves the classical image assertion of Theorem 1.4, Theorem 1.5 and Theorem 12.1. At that revision the proof of Proposition 11.3 reduced to a projective curvature bound. The [subsequent proof](projective-curvature.md) establishes that bound and completes Proposition 11.3 for both families.

## Statements and notation

Put $K=\mathbb C(z)$. For a label $f$ let $y_{f,j}$ be the generating series of its canonical companion of index $j$, with $j=0$ the seed. We count the function itself as the derivative of order zero. A label in the [Lean indexing convention](../BinomialPowerSums/CompanionJetsRepresentatives.lean) records a sign and $s=r-3$. The group calculation starts at $r=2$. The simultaneous statements start at $r=3$ since the two seeds agree at exponent two.

| Label | Number $m$ of companions | Differential order $d$ of the seed |
| --- | ---: | ---: |
| Ordinary $F_r$ | $\lfloor (r+1)/2\rfloor$ | $\lfloor (r+1)^2/8\rfloor$ |
| Normalized alternating $T_r$ | $\lfloor r/2\rfloor$ | $\lfloor r^2/4\rfloor$ |

In either row put $h=\lfloor (r-2)/4\rfloor+1$ and $e=\mathbf 1_{2\mid r}$. The first $h$ companions are solutions of the homogeneous equation. For $0\le j<m$ set

$$
\ell_{f,j}=
\begin{cases}
d-j-e,& j<h,\\
d,&j\ge h.
\end{cases}
$$

For any set $S$ of labels let $D_S$ be the subfield of $\mathbb C((z))$ generated over $K$ by all derivatives of its companions. Then

$$
\bigl(\partial^i y_{f,j}\bigr)_{f\in S,\;0\le j<m_f,\;0\le i<\ell_{f,j}}
$$

is a transcendence basis of $D_S/K$. If $S$ is finite this gives

$$
\operatorname{trdeg}_K D_S=
\sum_{f\in S}\left(m_f d_f-\binom{h_f}{2}-e_f h_f\right).
$$

For example, take $F_6$ and $T_6$ together. Their lengths are $(5,4,6)$ and $(8,7,9)$, respectively. The six companions have indices $0,1,2$ in each family. They contribute $15+24=39$ jointly independent entries. One may interleave the two triples, subject only to adjoining each homogeneous index zero before the corresponding index one.

The following declarations are in [JetProductTheorems](../BinomialPowerSums/JetProductTheorems.lean) and [JetProductExtensions](../BinomialPowerSums/JetProductExtensions.lean), in the namespace `CompanionJets`.

| Declaration | Conclusion |
| --- | --- |
| `simultaneous_bases` | All rational bases of the solution germs and all rational representatives, simultaneously. |
| `simultaneous_recurrences` | The same conclusion starting with any minimal recurrences annihilating the seeds. |
| `simultaneous_iff` | On the rational span of all the solution spaces, algebraic independence of series over $K$ is equivalent to linear independence of the germs over $\mathbb Q$. |
| `prescribed_independence`, `prescribed_basis` | Independence on every finite selection and the transcendence basis for any label set. |
| `prescribed_trdeg`, `prescribed_increments` | Total degree for finite selections and the successive degrees for every compatible enumeration. |
| `shifted_basis`, `shifted_steps` | Arbitrary finite changes in each row and an arbitrary starting derivative in each row. |
| `observation_trdeg`, `observation_increments`, `observation_basis` | Rank, increments and bases for rational observations mixing the labels of a finite set. |

An enumeration is an injection of the companion rows into $\mathbb N$. The [ordering requirement](../BinomialPowerSums/JetOrbitPredecessors.lean) concerns pairs $i<j<h$ of the same label only. The [predecessor field](../BinomialPowerSums/CompanionJetsBasis.lean) contains **all** derivatives of all earlier rows. Over this field the transcendence degree contributed by the next full row is $\ell_{f,j}$. The [mixed formula](../BinomialPowerSums/JetAffineSingletonMixedTower.lean) handles arbitrary orderings by taking the difference of the two projected degrees, including a zero increment when appropriate.

## The classical image

For each family [SignedCriticalAll](../BinomialPowerSums/SignedCriticalAll.lean) identifies the differential automorphism group of the generated solution field in its defining representation. The statement `ClassicalImage` includes a perfect pairing $B$ with $B(y,x)=(-1)^r B(x,y)$ and equality with the full group preserving $B$. At even exponent this includes the determinant $-1$ component. [SignedCriticalConjugacy](../BinomialPowerSums/SignedCriticalConjugacy.lean) gives a linear change of basis and an intertwining group isomorphism to the standard matrix group in Mathlib. Mathlib indexes the symplectic group by the half-dimension.

| Family | Odd $r$ | Even $r$ |
| --- | --- | --- |
| $F_r$ | `ordinary_symplectic_conjugacy` | `ordinary_orthogonal_conjugacy` |
| $T_r$ | `alternating_symplectic_conjugacy` | `alternating_orthogonal_conjugacy` |

These four declarations are in `SeedGalois`. At $r=2$ the first-order case is handled [separately](../BinomialPowerSums/SignedCriticalQuadratic.lean). For $r\ge3$ there are two issues beyond the pairing and irreducibility of the differential module.

### A rank-one variation

At every nonzero finite point at least $d-1$ independent Taylor solutions exist. At the positive radius the equation cannot have an entire fundamental matrix over the translated Laurent field. Indeed, [clearing the poles](../BinomialPowerSums/OrdinaryCriticalRegular.lean) would give a polynomial annihilator regular there for a suitable power of the local parameter times the seed. The [endpoint argument](../BinomialPowerSums/OrdinaryCriticalEndpoint.lean) excludes this by the moments of the torus symbol, including the endpoint weight introduced by that power. Thus a differential automorphism of a local solution field moves some matrix entry. It fixes the Taylor hyperplane pointwise, so its difference from the identity has [rank exactly one](../BinomialPowerSums/OrdinaryCriticalLocal.lean).

### Irreducibility under the unipotents

A reducible restriction to the unipotents would produce a [nonrational element with finite orbit](../BinomialPowerSums/SeedBlocksFinite.lean). The longest Jordan block and the distinct block lengths impose two restrictions on this orbit. Its elements are fixed by the small-rank variations and by the specified origin actions.

At a nonzero finite point the Taylor hyperplane forces the local group to act by differences of rank at most one. [Local descent](../BinomialPowerSums/SeedBlocksTaylor.lean) puts every orbit element in the unramified Laurent field. At zero, algebraicity removes the formal logarithm. In the alternating family, invariance under the deck action leaves only even coefficients in the quadratic parameter. See [SeedBlocksLog](../BinomialPowerSums/SeedBlocksLog.lean) and [SeedBlocksAll](../BinomialPowerSums/SeedBlocksAll.lean).

Clear a common polynomial denominator to make the orbit integral. The product of the $k$-th derivatives over this orbit is rational by invariance and has no finite pole by the local calculations. It is therefore a polynomial. At infinity the [balanced equation](../BinomialPowerSums/SeedBlocksBalanced.lean) supplies finite lattices stable under the Euler operator. For each orbit member $x$, all $z^k\partial^k x$ lie in one such lattice. Their products have bounded degree whenever they are rational. A nonzero polynomial product of the unscaled derivatives would give degree at least $k$ after scaling, contradicting the [uniform bound](../BinomialPowerSums/SeedBlocksDegree.lean) for large $k$. Some derivative vanishes, and repeated integration over the constant field forces rationality.

The [uniform unipotent theorem](../BinomialPowerSums/SeedBlocksAll.lean) and the [variation theorem](../BinomialPowerSums/OrdinaryCriticalVariation.lean) now apply to both signs. The [classical group criterion](../BinomialPowerSums/SeedClassical.lean) finishes the calculation.

## Why simultaneous independence follows

**Separate the homogeneous fields.** Put the solution fields on a common cover. The two families have distinct leading spectral values across all labels. At the reciprocal of a chosen value, [all smaller systems split](../BinomialPowerSums/SignedCriticalDisk.lean) over the Laurent field. The chosen system has the rank-one variation above. To obtain one automorphism acting on the whole compositum, [change the base of the joint system](../BinomialPowerSums/JetProductBaseChange.lean), embed its solution field, and restrict a local automorphism. This construction retains the fixed fields of every smaller label.

The variation normally generates its classical factor. Starting at the largest spectral value, [cancel the actions on larger factors](../BinomialPowerSums/JetProductNormal.lean) in descending order. Restriction is surjective on each factor by Picard–Vessiot extension. The result is [independently supported actions](../BinomialPowerSums/JetProductInertia.lean). The [restriction isomorphism](../BinomialPowerSums/SignedCriticalProduct.lean) identifies the homogeneous differential automorphism group of the compositum with the product of the individual groups.

**Homogeneous columns.** The [single-label calculation](../BinomialPowerSums/JetOrbitColumnsBasis.lean) uses the stabilizer of the earlier columns and the invariant pairing. The loss for a new homogeneous column is $j+e$. An algebraic relation over the other solution fields descends to the ground field by [acting on the chosen factor](../BinomialPowerSums/JetProductDescent.lean). Consequently the homogeneous blocks retain their independence in the product.

**Inhomogeneous columns.** Variation of constants gives primitives whose derivatives lie in the corresponding homogeneous field. The [primitive relation lemma](../BinomialPowerSums/JetPrimitiveRelation.lean) proves the needed Kolchin–Ostrowski implication by differentiating a polynomial relation of minimal degree. A nontrivial dependence would put a nonzero constant linear combination of primitives in the homogeneous compositum.

On each factor the central scalar $-1$ negates all the integrands. Subtracting its independently supported action isolates the contribution of that label. An action on another factor changes this difference by a constant. The first sign change negates the constant, so it vanishes. This [second difference](../BinomialPowerSums/JetProductDifference.lean) brings the isolated primitive into the single homogeneous field. There [central symmetrization](../BinomialPowerSums/JetAffineDescent.lean) would give a rational correction, excluded by the [classification of the companion solutions](../BinomialPowerSums/JetAffineSeparation.lean). Each inhomogeneous column thus contributes all $d$ prescribed derivatives.

**Arbitrary representatives.** Passing from one representative of a germ to another adds a polynomial to its generating series. A rational basis change acts linearly on the series up to these polynomials. Each polynomial relation uses only finitely many labels. This proves Theorem 1.5 for all rational choices. The [germ criterion](../BinomialPowerSums/JetProductValues.lean) extends the argument to rational mixtures.

For a finite set of labels, let $U_f$ be the span of the projected germs of some observations and let $H_f$ be the span of the first $h_f$ canonical companions. Write $m'_f=\dim U_f$ and $h'_f=\dim(U_f\cap H_f)$. The [degree of the observation field](../BinomialPowerSums/JetAffineSingletonMixedRank.lean) is

$$
\sum_f \left(m'_f d_f-\binom{h'_f}{2}-e_f h'_f\right).
$$

Here the field includes all derivatives of the observations. This qualification matters even for a single observation involving several labels.

## Proposition 11.3

**Historical note.** The following section records the reduction at the revision cited above. See the [complete proof](projective-curvature.md) for the construction of the integral action and the sharp result on both compactifications.

At the revision described here the geometric assertions concern the original parameter field $\mathbb Q(z)$. The [geometric application](../geometry/BoundaryStrata/SeedProjectiveFiltration.lean) realizes the seeds on the literal smooth affine hypersurfaces in degree $r-2$, and on smooth projective varieties in degrees at most $r-2$. The exact least degree is proved for $r=2,3$. To treat $r\ge4$ one must exclude every degree $0<j<r-2$. The [long block](../BinomialPowerSums/GeometricObstructionLongBlock.lean) of length $r-1$ and exclusion of degree zero are already available.

### Descent to the projective case

The [horizontal Mayer–Vietoris argument](../BinomialPowerSums/ComparisonDescent.lean) applies to any simple connection which occurs as a subquotient of smooth degree-$d$ cohomology. If it is invisible on the two pieces of a union, it occurs in degree $d-1$ on their intersection. Induction leads to an integral standard smooth affine chart in some degree $q\le d$. To ensure [integrality](../BinomialPowerSums/ComparisonIntegralEtale.lean), choose a prime factor through the point in a standard étale presentation over a polynomial ring. Invert the complementary factor, which cannot vanish there because the derivative is a unit.

On a resolved compactification of that chart the constituent lies either on the compactification or on a closed boundary stratum, with a further drop in degree in the latter case. Both are projective. Thus [ProjectiveDescent](../geometry/BoundaryStrata/ProjectiveDescent.lean) gives a projective realization of degree at most $d$. In particular, for a simple connection the least smooth and least projective degrees agree whenever either exists. This step by itself leaves their common value undetermined for the higher seeds.

### The arithmetic comparison at this stage

Let $T$ denote the Euler connection on cochains and let $\psi_p=T-T^p$. This convention differs by a sign from the usual Euler $p$-curvature after reduction. The seed calculation gives a [nonzero coefficient modulo large primes](../BinomialPowerSums/GeometricDegreePrimes.lean) for powers below $r-1$. For a lower bound on the least degree, it therefore suffices to control $\psi_p^{j+1}$ on smooth projective degree-$j$ cohomology.

[ComparisonProjectiveReduction](../BinomialPowerSums/ComparisonProjectiveReduction.lean) works on an integral complex before reduction. In its filtered quotient modulo $p$, the [Cartan calculation](../BinomialPowerSums/GeometricDegreeFiltered.lean) shows that $\psi_p^{j+1}x$ is a coboundary for a degree-$j$ cocycle $x$. Lifting the primitive gives

$$
\psi_p^{j+1}x=dy+pw.
$$

The differential commutes with $\psi_p$, so $p\,dw=0$. Cancellation on cochains makes $w$ a cocycle. A finite module containing the images of the integral cycles then bounds its coordinates at the good primes. The [row argument](../BinomialPowerSums/ComparisonProjectiveRows.lean) derives this finiteness from a finite filtration with finitely generated row cohomology and the indicated lifting property. No injectivity of reduction on cohomology is needed for this step.

**Input at this revision.** Construct these data for every smooth projective model over $\mathbb Q(z)$ in the positive degrees in question, with the Euler action inducing its Gauss–Manin connection and with filtered cochain reductions at arbitrarily large primes. The declaration `seed_sharp_of_projective_cochains` retains `ProjectiveCochainsBelow` as a hypothesis. The weaker curvature input is displayed in [ComparisonProjective](../BinomialPowerSums/ComparisonProjective.lean). The classical reference for the geometric monodromy estimate is Katz, [*Nilpotent connections and the monodromy theorem*](https://doi.org/10.1007/BF02684688), Theorems 14.1 and 14.3.

An alternative approach on the affine chart uses [a bound on denominators of classes of forms](../BinomialPowerSums/ComparisonPositive.lean). A fixed $\mathbb Q(z)$-linear functional detects a Laurent coefficient with denominator divisible by $p^{r-2}$ on a closed form of degree $O(p)$ for every sufficiently large prime. The form and the coefficient index may vary with $p$. The [logarithmic model](../BinomialPowerSums/ComparisonPositiveModel.lean) bounds the cost in degree $j$ by $p^j$ under explicit hypotheses on local Laurent expansions and the logarithmic image. This model is also conditional in general. For $r\ge3$ on [the affine line with finitely many moving rational punctures](../BinomialPowerSums/ComparisonBoundExclusion.lean), exclusion is unconditional.

### Relation to the classical theorem

The following argument is **informal**. It identifies the precise link between the geometric theorem in the literature and `ProjectiveCurvatureBelow`. It uses the arithmetic result in Katz, [*Nilpotent connections and the monodromy theorem*](https://web.math.princeton.edu/~nmk/old/nilpconn.pdf), Theorem (10.0), with the conventions of (5.5)–(5.6) and (9.1). The proof concerns a fixed smooth projective variety and a fixed degree $j$.

1. Spread a projective embedding over a localization $R=\mathbb Z[z,1/g]$ with $0\ne g\in\mathbb Z[z]$. For example, clear denominators in finitely many homogeneous defining equations. The resulting projective morphism is smooth over the generic point. Remove the image of its nonsmooth locus, which is closed by properness, and shrink to a principal open again. By generic freeness and properness one can further shrink so that the Hodge and de Rham cohomology sheaves are locally free. Take a free basis of the degree-$j$ de Rham group after one more shrinking. The comparison with the generic fibre respects the connection because the connecting map of the differential sequence is natural under localization. Compare Katz, §8, especially (8.1)–(8.3).
2. By Theorem (10.0) the Gauss–Manin connection is globally nilpotent of exponent at most the number of nonzero Hodge terms of total degree $j$. There are at most $j+1$ terms. If the cohomology group is zero the estimate is immediate. For all sufficiently large primes the reduction of $g$ is nonzero, and the theorem applies on that fibre.
3. Set $\theta=z\,d/dz$ and $T=\nabla_\theta$. In characteristic $p$ the operator $\theta^p$ is a derivation. It agrees with $\theta$ on $z$ and on constants, hence on $\mathbb F_p[z,1/\bar g]$. Consequently $T-T^p$ reduces to the negative of the $p$-curvature at $\theta$. The reduced $(j+1)$-st power vanishes. In the chosen basis each column of $(T-T^p)^{j+1}$ therefore lies in $pR^n$, where $n$ is the rank.
4. Let $a$ be the lowest nonzero coefficient of $g$. For $p\nmid a$ every coefficient of the Laurent expansion of $1/g$ at zero is $p$-integral. This follows by factoring out the lowest power of $z$ and inverting the remaining unit recursively. Thus every entry of those columns lies in $p\mathbb Z_{(p)}((z))$. The [matrix criterion](../BinomialPowerSums/GeometricDegreePrimes.lean) now gives the exact weaker coefficient test used in Lean, including passage to arbitrary rational vectors and linear functionals.

The argument allows the order $R$, the basis and the excluded primes to depend on the variety and on $j$. The arithmetic comparison requires no uniform choice across the projective models. The subsequent [integral cochain proof](projective-curvature.md) verifies the projective curvature estimate directly.

## Reproduction

The [main library](../README.md#verification) and the [geometric application](../geometry/README.md) have separate builds. The [main theorem index](../verification/MainResults.lean) and [geometry audit](../geometry/Audit.lean) identify their public statements. The proof revision uses the pinned toolchain and dependencies. The main declaration audit checks dependencies against `propext`, `Classical.choice` and `Quot.sound`. The [continuation audit](../verification/ContinuationAudit.lean) also rechecks serialized declaration types and available bodies directly in the kernel.

### Verification of the pinned revision

| GitHub Actions run | Result |
| --- | --- |
| [Verify Lean](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49538874570) | Passed. The declaration audit covered 43,455 serialized entries in 2,010 project modules. The continuation replay checked 21,691 types and 21,470 bodies in 1,045 modules. |
| [Verify main-result components](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49538874536) | Passed. All 53 component builds succeeded. |
| [Verify boundary resolution](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49538874554) | Passed. The geometry audit covered 816 entries in 37 modules and replayed 540 types and 534 bodies in 22 modules. |

The replay counts refer to the modules selected by each continuation audit. They overlap with the corresponding declaration counts. The separate [first proof commit](https://github.com/KhaiHoanMath/binomial-power-sums/commit/a6ac02926f2c94530b7044023f5b750e85a29a6d) contains the full images and derivative results independently of the new geometric descent proofs.
