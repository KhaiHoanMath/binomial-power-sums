# Binomial power sums, monodromy and arithmetic

Lean 4 proofs accompanying Khai-Hoan Nguyen-Dang’s manuscript on the ordinary and normalized alternating binomial power sums

$$
F_r(n)=\sum_{k=0}^n\binom{n}{k}^{r},
\qquad
T_r(n)=\sum_{k=0}^{2n}(-1)^{n+k}\binom{2n}{k}^{r}.
$$

For integer exponents the least recurrence orders over $\mathbb C(n)$ are $m_r=\lfloor(r+1)/2\rfloor$ for $F_r$ ($r\ge1$) and $a_r=\lfloor r/2\rfloor$ for $T_r$ ($r\ge2$). Here a recurrence holds for all sufficiently large $n$, and its order is the difference between its largest and smallest shifts with nonzero coefficients. Solutions that agree on a tail represent the same germ.

[Manuscript (PDF)](paper/binomial-power-sums.pdf) · [LaTeX source](paper/binomial-power-sums.tex) · [Comparison of the paper and Lean proofs](docs/proof-comparison.md) · [Lean theorem index](verification/MainResults.lean)

## Scope of the formalization

[Middle degree and curvature](docs/projective-curvature.md) · [Galois images and derivative bases](docs/formalization-joint-images-2026-12-15.md) · [Guide by theorem number](docs/revised-results.md) · [Proof revision](https://github.com/KhaiHoanMath/binomial-power-sums/tree/4c395411340a2d0560b693019e54940a43239cc8)

The [full differential Galois group](BinomialPowerSums/SignedCriticalConjugacy.lean) of each seed over $\mathbb C(z)$ is symplectic for odd $r$ and orthogonal for even $r$, for every $r\ge2$. Lean gives the change of basis to the standard matrix group and proves that the actions agree.

For both families and all $r\ge3$ together, choose **any rational basis** of each minimal recurrence space and **any rational representatives**. Their generating series are [algebraically independent](BinomialPowerSums/JetProductTheorems.lean) over $\mathbb C(z)$. No spacing of the exponents or restriction on repeated companion indices is needed.

The same file proves the **entire derivative basis** in Theorem 12.1. Write $m$ for the recurrence order, $d$ for the differential order of the seed, $h=\lfloor(r-2)/4\rfloor+1$ and $e=\mathbf1_{2\mid r}$. For the companion of index $j$, take the first $d-j-e$ derivatives if $j<h$ and the first $d$ otherwise, beginning at order zero. Thus each label contributes $md-\binom{h}{2}-eh$ to the transcendence degree.

For example, taking all of $F_6$ and $T_6$ together gives **39 independent entries**. The lengths are $(5,4,6)$ and $(8,7,9)$, respectively. The [relative degrees and shifted derivatives](BinomialPowerSums/JetProductExtensions.lean) also cover rational combinations across different labels.

**Proposition 11.3.** For both families and every $r\ge2$, the [least cohomological degree](geometry/BoundaryStrata/SeedSharpProjective.lean) of the minimal seed module is **$r-2$**. It occurs on a smooth projective compactification of its own torus hypersurface over $\mathbb Q(z)$. No smooth variety over this field realizes it in a smaller degree.

The proof uses an [integral calculation of Euler curvature](docs/projective-curvature.md). For smooth projective cohomology in degree $j$, Lean constructs a free model in which $(T^p-T)^{j+1}=0$ after reduction modulo $p$, where $T$ is the operator induced by $\nabla_{z\partial_z}$. For either minimal seed equation the [nilpotence index](geometry/BoundaryStrata/SeedSharpEuler.lean) in a fixed model is exactly $r-1$ for every sufficiently large prime.

## Theorems

| Manuscript | Formalized statement |
| --- | --- |
| **1.1. Orders and spectra** | The least orders are $m_r$ for every $r\ge1$ and $a_r$ for every $r\ge2$, attained over $\mathbb Q(n)$. The respective integral spectral product divides the leading characteristic polynomial of every recurrence. For a recurrence of least order, the leading characteristic polynomial is a nonzero scalar multiple of the spectral product. [Ordinary order](BinomialPowerSums/OrdinaryOrders.lean) · [Alternating order](BinomialPowerSums/AlternatingOrders.lean) · [Ordinary spectrum](BinomialPowerSums/OrdinaryCharacteristic.lean) · [Alternating spectrum](BinomialPowerSums/MainTheorems.lean) |
| **1.2. Irreducibility** | The monic minimal operator is defined over $\mathbb Q(n)$ and irreducible over $\mathbb C(n)$. It generates the annihilator left ideal of every nonzero complex solution germ. [Principal annihilators](BinomialPowerSums/PrincipalAnnihilator.lean) |
| **1.3. Rational solutions** | The ratio limit gives a rational-linear isomorphism onto the span of $1,\pi^2,\ldots,\pi^{2(q-1)}$, where $q$ is the least order. Its polynomial degree determines denominator growth. Bounded denominators, finitely many denominator primes, global boundedness, and rational diagonality modulo a polynomial characterize the rational multiples of the original sum. [Period isomorphisms](BinomialPowerSums/MinimalPeriodIsomorphism.lean) · [Arithmetic of the degree](BinomialPowerSums/MinimalAperyDegree.lean) · [Boundedness and integer lattices](BinomialPowerSums/MinimalArithmetic.lean) |
| **1.4. Grade, geometric origin and differential order** | For a nonzero rational solution with ratio limit $P(\pi^2)$, put $J=\deg P$. Every rational representative defines a $G$-function of exact grade $2J$, and its least differential order over $\mathbb Q(z)$ exists and is at least $2J+1$. For $r\ge2$ the [sharp order formulas](BinomialPowerSums/SeedSharpOrders.lean), [canonical criterion](BinomialPowerSums/SeedSharpRepresentatives.lean) and [complex irreducibility](BinomialPowerSums/ComplexSeedSimple.lean) apply to both families. The differential module $D/DL$ of the monic minimal equation is an iterated extension of subquotients of smooth proper Gauss–Manin modules over $\mathbb Q(z)$. The companion geometry build proves grade and geometric origin for ordinary $r\ge1$ and alternating $r\ge2$. [Geometric statement](geometry/BoundaryStrata/GeometricOperator.lean) · [Geometric origin](geometry/BoundaryStrata/GeometricOrigin.lean) · [Boundary resolution](geometry/README.md) · [Grade](BinomialPowerSums/MinimalSolutionGrades.lean) · [Least differential order](BinomialPowerSums/LeastDifferentialOrder.lean) · [First differing coefficient](BinomialPowerSums/FirstDifferenceRoot.lean) |
| **1.4. Differential Galois groups** | Both signs, every $r\ge2$. The [image computation](BinomialPowerSums/SignedCriticalAll.lean) gives the full isometry group. The [matrix conjugacies](BinomialPowerSums/SignedCriticalConjugacy.lean) identify it with $\mathrm{Sp}_d(\mathbb C)$ or $\mathrm{O}_d(\mathbb C)$. |
| **1.5. Simultaneous independence** | [All rational bases and representatives](BinomialPowerSums/JetProductTheorems.lean) for both signs and every $r\ge3$ together. For arbitrary rational mixtures, [linear dependence of the germs](BinomialPowerSums/JetProductExtensions.lean) is the only obstruction. |
| **11.3. Cohomological degree** | The least degree is $r-2$ among all smooth realizations and among projective ones. [Both resolved hypersurfaces](geometry/BoundaryStrata/SeedSharpProjective.lean) · [Projective curvature](BinomialPowerSums/KatzProjectiveCurvature.lean) · [Uniform nilpotence](BinomialPowerSums/KatzProjectiveNilpotence.lean) |
| **12.1. Derivative bases** | The [prescribed basis, total degree and successive relative degrees](BinomialPowerSums/JetProductTheorems.lean) hold without an image hypothesis. The [product of the homogeneous groups](BinomialPowerSums/SignedCriticalProduct.lean) is identified by restriction. |
| **8.3 and Appendix B. The cubic denominators** | The finite-prefix denominator is determined exactly by the two rational initial values. A quadratic transformation gives integrality of the normalized secondary solution at the prime $2$. [Exact denominators](BinomialPowerSums/FranelExactDenominators.lean) · [Secondary transformation](BinomialPowerSums/FranelQuadraticTrace.lean) |
| **Appendix A. Summation certificates** | Every minimal recurrence with rational polynomial coefficients has a unique rational summation certificate. Lean computes its reduced denominator and numerator degree and proves divisibility of the cleared numerator by $k^r$, for both signs. [Certificate theorems](BinomialPowerSums/SummationCertificates.lean) |

At $r=2$, both seeds are the central binomial coefficients. Lean realizes every representative on the finite étale cover obtained by adjoining the branch $(1-4z)^{-1/2}$ to $\mathbb Q(z)$. Here $H^0_{\mathrm{dR}}$ is the kernel of the universal relative derivation. Expansion embeds this cohomology group into $\mathbb Q((z))$, commutes with differentiation, and detects every rational differential annihilator. [Finite étale model](BinomialPowerSums/CentralBinomialGeometry.lean)

For every $r\ge2$, the affine period comparison sends a tuple of relative de Rham classes and its finite-prefix polynomial to the generating series $G$ of the chosen representative. If $L$ is its monic minimal differential operator and $D=\mathbb Q(z)[\partial]$, the induced horizontal quotient is $D/DL$. Evaluation sends the class of $P$ to $PG$ in $\mathbb Q((z))$. When $L$ has order $\mu$, the first $\mu$ derivatives $G,G',\ldots,G^{(\mu-1)}$ form a basis of that span. The same operators give meromorphic germs at every center of the convergence disk, including centers at which their coefficients have poles. [Affine period classes](BinomialPowerSums/AffinePeriodSums.lean) · [Minimal operator quotient](BinomialPowerSums/MinimalOperatorQuotient.lean) · [Comparison of germs](BinomialPowerSums/FormalGermEquivalence.lean) · [Comparison with §11](docs/proof-comparison.md#differential-order-and-geometric-origin)

## Two examples

**A composite exponent.** For $T_6$ the least recurrence order is three. The [least differential order](BinomialPowerSums/SeedSharpOrders.lean) of its generating series is nine. The first two canonical companions span the homogeneous Taylor solutions. A representative with nonzero third companion coefficient has differential order ten. Two of its characteristic roots are $(2+\sqrt3)^6$ and $(2-\sqrt3)^6$. Their product is $1$ and their sum is $2702$. The third root is $64$. Thus every recurrence has a leading characteristic polynomial divisible by $(X-64)(X^2-2702X+1)$. This is the alternating entry for $r=6$ in the manuscript’s table in §3. [Checked calculation](BinomialPowerSums/AlternatingSix.lean)

**The cubic Franel recurrence.** For its solution with $v_0=0$ and $v_1=1$, the ratio $v_n/F_3(n)$ tends to $\pi^2/24$. The common denominator of $v_0,\ldots,v_N$ is exactly the square of the least common multiple of the odd integers through $N$. Lean proves the exact denominator for every rational pair of initial values. At odd primes it uses the cubic deformation and the Franel determinant. At $2$ it uses the quadratic transformation in Appendix B. The shorter proof in §8 uses the Eichler integral of Calegari, Dimitrov and Tang. Every rational solution outside the Franel line has least differential order three, even after arbitrary changes to finitely many coefficients. [Exact cubic denominators](BinomialPowerSums/FranelExactDenominators.lean) · [Quadratic transformation](BinomialPowerSums/FranelQuadraticTrace.lean) · [Exact differential order](BinomialPowerSums/FranelDifferentialOrder.lean)

For general $r$, the companion ratios have the following limits, with $j\ge0$ arbitrary in the ordinary formula and $2j<r$ in the alternating formula. The alternating basis uses $0\le j<a_r$. When $r\ge3$ is odd the extra coefficient at $j=(r-1)/2$ vanishes identically. [Franel’s recurrence](BinomialPowerSums/ClassicalFranel.lean) · [Ordinary limit](BinomialPowerSums/AllApery.lean) · [Alternating limit](BinomialPowerSums/AlternatingApery.lean) · [Odd boundary](BinomialPowerSums/OddBoundary.lean)

$$
\lim_{n\to\infty}\frac{A_{r,j}(n)}{F_r(n)}
 =\pi^{2j}[x^{2j}]\left(\frac{x}{\sin x}\right)^r,
\qquad
\lim_{n\to\infty}\frac{B_{r,j}(n)}{T_r(n)}
 =\pi^{2j}[x^{2j}]\cos x\left(\frac{x}{\sin x}\right)^r.
$$

## Denominators on a tail

Let $D_U(N)$ be the least common multiple of the reduced denominators of $U(n)$ from a fixed starting index through $N$. For $r\ge2$ and a nonzero solution with limit polynomial of degree $J$, both families have grade $2J$. Their exponential denominator growth rates differ for $J>0$ and both vanish for $J=0$.

| Family | Limit of $N^{-1}\log D_U(N)$ | Integer-valued solution germs |
| --- | --- | --- |
| Ordinary | $2J$ | $\frac12\mathbb Z F_r$ |
| Alternating | $0$ for $J=0$, and $4J-1$ for $J>0$ | $\frac1{g_r}\mathbb Z T_r$, where $g_r=\prod_{p-1\mid r-1}p$ over primes $p$ |

For even $r$, $g_r=2$. For odd $r\ge3$, it is the reduced denominator of the Bernoulli number $B_{r-1}$. The proof comparison gives the sharper estimates in terms of the least common multiple and the Chebyshev function. [Integer lattices](BinomialPowerSums/MinimalArithmetic.lean) · [Bernoulli denominator](BinomialPowerSums/Bernoulli.lean) · [Sharp estimates](docs/proof-comparison.md#apéry-limits-denominator-growth-and-integer-lattices)

## Earlier proof reports

The [seed action report](docs/formalization-seed-actions-2026-12-15.md) describes the Jordan patterns, the ramified index and earlier simultaneous selections. The [sharp-order report](docs/formalization-derivative-separation-2026-12-15.md) explains the seed equations and their irreducibility. Earlier reports cover [relative fifth-power fields](docs/formalization-relative-fields-2026-12-15.md), [Bessel product ranks](docs/formalization-bessel-fields-2026-12-15.md), [quartic orthogonal and fifth-power affine groups](docs/formalization-orthogonal-affine-2026-12-14.md), [mixed fields](docs/formalization-mixed-fields-2026-12-14.md) and [companion bases](docs/formalization-companion-bases-2026-12-14.md). The [geometric comparison](docs/middle-degree-monodromy-audit-2026-12-14.md) records the earlier approach via local monodromy. The [curvature proof](docs/projective-curvature.md) resolves the question.

## Reproducing the manuscript and computations

The PDF and LaTeX source describe the earlier Lean snapshot cited in the paper. For the later proofs, including the two resolved hypersurfaces and the curvature index, use the [current theorem guide](docs/revised-results.md).

The [standalone LaTeX source](paper/binomial-power-sums.tex) contains the
bibliography and all three mathematical figures. The
[paper build instructions](paper/README.md) also describe the exact
certificate checks for both signs through exponent 14. The
[software citation](CITATION.md) identifies both the current proof snapshot
and the earlier revision cited by the manuscript.

## Verification

The boundary resolution has a companion build with a pinned formalization of embedded resolution in characteristic zero. Its audit checks geometric origin, both middle-degree theorems and the exact curvature index, including the logarithmic comparison and horizontal residue maps. [Build the geometric application](geometry/README.md)

The project pins Lean 4.33.1 and the revisions of Mathlib and the prime number theorem dependency. With Lean managed by elan, run these commands at the root of a checkout. [Toolchain](lean-toolchain) · [Dependency manifest](lake-manifest.json)

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true verification/MainResults.lean
lake env lean -DwarningAsError=true verification/Audit.lean
lake env lean -DwarningAsError=true verification/ContinuationAudit.lean
```

The workflow checks that the root module imports every proof file and treats warnings as errors. The theorem index checks the exponent ranges and the target of the affine period comparison. The audit checks each serialized declaration, including private declarations and generated proofs that share a name. It rejects project axioms and allows only `propext`, `Classical.choice`, and `Quot.sound` in dependencies. [Verification workflow](.github/workflows/verify.yml) · [Axiom audit](verification/Audit.lean)

The [continuation audit](verification/ContinuationAudit.lean) also
replays every new serialized declaration type and available body through
Lean's kernel, checks equality with its declared type, and rejects unsafe
or partial declarations in the new modules.

The [component workflow](.github/workflows/verify-components.yml) additionally
builds the formal local systems, both Bessel Taylor images, finite
derivative-field towers, and actual joint-field comparison endpoints
independently. Its matrix includes the mixed derivative fields, the unrestricted classical images, the exact degree of the prescribed jets, the repeated companion families and the two projective curvature theorems. The optional command
`python3 verification/check_signed_sextic_certificate.py` checks every
coefficient of the signed determinant by an independent exact expansion.
The Lean theorem remains the authoritative proof.

The Lindemann–Weierstrass modules adapt Yuyang Zhao’s Mathlib proof to this toolchain. The individual files record their authorship and source revisions. [Upstream proof](https://github.com/leanprover-community/mathlib4/tree/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/NumberTheory/Transcendental/Lindemann) · [Apache 2.0 license](LICENSES/Apache-2.0.txt)
