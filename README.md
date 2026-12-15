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

[Lean proofs for *Binomial power sums, monodromy and arithmetic*](docs/revised-results.md) follows the revised numbering. The guide links each result to its Lean declarations and states the remaining hypotheses.

* **Appendix A** includes the four degree upper bounds of Theorem A.3 and the negative-row divisibility assertions of Proposition A.4 for all exponents in their respective ranges. The exact primitive degree remains conjectural.
* **Theorem 1.4** includes exact grades, geometric origin, seed differential-order upper bounds, arithmetic lower bounds, and the stated low-exponent exact cases. The actual ordinary quartic differential Galois group is now identified with the full $O_3(\mathbb C)$, including both determinant components. Its homogeneous formal Taylor solutions are exactly the scalar seeds: a rational representative of a nonzero quartic recurrence germ has least order three precisely for the exact scalar-seed representative and order four otherwise, over both $\mathbb Q(z)$ and $\mathbb C(z)$. Complete formal Bessel bases, their actual companion identities, and the sharp dimensions over every characteristic-zero coefficient field of both factorial-restored logarithmic product spaces are now proved for every positive exponent. These dimensions are $\lfloor(r+1)^2/8\rfloor$ and $\lfloor r^2/4\rfloor$; propagating a scalar seed annihilator to those spaces remains necessary for the general sharp-order conclusion. The Taylor parts over every characteristic-zero coefficient field are exactly the canonical companion spans at $0\le j\le\lfloor(r-2)/4\rfloor$ for $r\ge2$, with the required even descent for the alternating family. The all-exponent sharp orders, simplicity, classical Galois images, and homogeneous-solution criterion for the minimal scalar operators still require further work; `SeedSolutionSpan` remains an input in general.
* **Theorem 1.5** includes complete rational solution bases for $F_3,F_4,F_p,F_q,T_3,T_4,T_5,T_u,T_v$ whenever $5\le p<q$ and $6\le u<v$, and every last companion of both signs. The explicit case $F_3,F_4,F_5,F_6,T_3,T_4,T_5,T_6,T_7$ gives twenty-one jointly independent generators. A new tower theorem retains all ordinary companions at a fixed positive index and two distinct admissible ordinary rows at every higher index, together with individually prescribed signed rows; exponents may recur between tower levels. The mixed variable-index theorem also combines an arbitrary finite or infinite ordinary family, with one independently chosen positive companion index at each distinct exponent at least five, with up to six signed companions at distinct signed exponents and separately prescribed admissible indices. For every finite signed size there is also one signed cutoff uniform over the entire ordinary family and both index assignments. Finite-prefix changes are covered. Repeated signed tails are covered over a signed base of at most six distinct exponents, with two distinct admissible signed rows at each tail index and ordinary indices in their recurrence-basis ranges. After any fixed finite adjunction, including complete derivative fields of finitely many recurrence families, arbitrary fixed-size ordinary or signed tuples with distinct exponents remain independent above an index-uniform cutoff. The new anchored-block theorem retains every positive companion at one prescribed ordinary exponent at least five, together with one independently prescribed positive-index companion at each of an arbitrary, possibly infinite, family of other distinct ordinary exponents at least five. Independence holds over all derivatives of the ordinary and alternating seeds with exponents at least three; the finite-prefix statement follows as a special case. For the nine complete spaces above, arbitrary finite rational mixtures now have purely transcendental value fields whose degrees equal their rational germ ranks; membership, inclusion, equality, and successive relative degrees are classified by the corresponding germ spans. The same exact value-field classification applies to arbitrary finite rational mixtures in the entire infinite anchor-plus-background-and-seed span. These statements include dependent families and finite-prefix changes. The unrestricted simultaneous assertion containing all intermediate companions remains unformalized.
* **Theorem 12.1** now also includes arbitrary finite rational quartic families, with rational complete derivative field of degree $3d-e$, where $d$ is the germ-span dimension and $e$ is its intersection dimension with the seed line. Their exact successive relative degrees and initial-jet transcendence bases are proved in every order, including dependent families and finite-prefix changes. Arbitrary finite interleavings of ordinary cubic, ordinary quartic, and alternating-cubic representatives have rational complete derivative field of degree $2d_3+3d_4-e_4+2\delta$, with exact successive degrees and initial-jet transcendence bases in every order; $\delta$ records whether the alternating-cubic germ span is nonzero. The earlier results include the full symplectic Galois image of the actual ordinary fifth-power seed equation. Every finite rational family of fifth-power solution germs has a purely transcendental complete derivative field over $\mathbb C(z)$ of transcendence degree $4d$, where $d\le3$ is its rational germ-span dimension. For independent germs, four consecutive jets of each representative, with separately chosen starting orders, give rational coordinates for the entire field. A complete basis gives twelve coordinates; arbitrary rational representatives and finite-prefix changes are allowed. The full fifth-power field can also be retained inside prescribed mixed companion towers. The actual augmented field containing the complete homogeneous fundamental system and the two particular companion columns now has differential Galois group $(\mathbb C^4\times\mathbb C^4)\rtimes\operatorname{Sp}_4(\mathbb C)$, with both translation columns and every homogeneous lift realized. The fifth seed now contributes exact relative derivative degree four over the complete homogeneous quartic Picard–Vessiot field and also over the complete augmented quartic field containing its actual first companion. Every four consecutive fifth seed derivatives give rational coordinates over that base; the full relative symplectic action is proved by extension, normality, and conifold translations. The actual augmented quartic origin factor is identified with the relative base by a differential field map, without assuming individual columns are preserved. The complete three-companion fifth derivative field also has relative degree twelve over the full augmented quartic factor, with independently shifted four-derivative blocks as rational coordinates. In the original Laurent-series field, the complete canonical ordinary quartic–fifth derivative collection has exact transcendence degree seventeen: two quartic seed derivatives, three quartic positive-companion derivatives, and four derivatives of each fifth companion form a rational coordinate system. The five canonical functions contribute exactly two, three, four, four, and four relative degrees in every ordering. Earlier cubic/quartic and higher derivative-pair results remain available. Complete bases and exact successive relative transcendence degrees for arbitrary higher-exponent collections remain unformalized.
* **Proposition 11.3** retains the sharp smooth projective cases at exponents two and three. For every $r\ge2$, the entire actual ordinary or signed seed connection, every finite-dimensional horizontal subquotient, and the seed's least scalar differential module now have a finite projective filtration: each piece is a horizontal subquotient of $H^m$ on a smooth projective scheme of relative dimension $m\le r-2$, over the original parameter field. This bounded statement requires no seed-simplicity hypothesis. The simple ordinary quartic and fifth-power modules have $1\le m\le2$ and $1\le m\le3$, respectively. For every nilpotent-residue formal system, the complete solution space, all variation-kernel bounds, and the equivalence between formal monodromy invariance and Taylor solutions are now proved. The general sharp degree and the required geometric local-monodromy comparison remain unformalized.


The [latest continuation: relative fifth-power fields, scalar extension, and mixed companion germs](docs/formalization-relative-fields-2026-12-15.md) gives the relative symplectic and affine actions, exact relative fifth derivative degrees four and twelve, the complete ordinary quartic–fifth derivative field of degree seventeen, characteristic-zero Taylor classifications, anchored ordinary blocks, and exact finite mixed value fields. The [preceding continuation: Bessel product ranks, formal monodromy, and finite derivative fields](docs/formalization-bessel-fields-2026-12-15.md) gives the all-exponent product calculations, exact three-family derivative-field formulas, and actual joint local comparison. The [preceding continuation: quartic orthogonal and fifth-power affine groups, nine complete spaces, and formal restoration](docs/formalization-orthogonal-affine-2026-12-14.md) gives the new group isomorphisms, exact quartic criterion, and broader simultaneous families. The [preceding continuation: mixed families, complete derivative fields, and projective filtrations](docs/formalization-mixed-fields-2026-12-14.md) gives the new statements and proof arguments. The [preceding individual-index and companion-basis continuation](docs/formalization-companion-bases-2026-12-14.md) gives the statements, proof arguments, verification results, and remaining obligations. The [monodromy audit](docs/middle-degree-monodromy-audit-2026-12-14.md) identifies the geometric comparison still needed for sharp middle degree. The [preceding Galois-descent continuation](docs/formalization-galois-descent-2026-12-14.md) proves the full fifth-power Galois image and prescribed quintuples. The [uniform-projective continuation](docs/formalization-uniform-projective-2026-12-14.md) supplies uniform families, solution-field comparison, and absolute projectivity. The [mixed-space continuation](docs/formalization-mixed-spaces-2026-12-13.md) records the eight-space and faithful-action results.

[Earlier statements and proof boundaries](docs/formalization-2026-12-13.md)

The [previous continuation](docs/formalization-unbounded-2026-12-13.md)
proves simultaneous infinite coincident multiplicity in both families
at every positive index, simplicity of the actual $F_5$ derivative span over
$\mathbb C(z)$, a nondegenerate alternating form on its four constructed
solutions, and the dimension and first residue of the defining torus
hypersurfaces. It gives the precise statements
and the proof of infinite harmonic rank.


The [continuation](docs/formalization-continuation-2026-12-13.md) proves
algebraic independence of any three ordinary first companions over all
seed derivatives, and also of the four ordinary first companions at
exponents $3,4,5,6$. The latter combine with all seeds, one alternating
first companion, and two companions of each family at every higher index.
It also constructs formal local blocks of lengths three
and four in the minimal quartic and fifth-power scalar modules, a
four-dimensional fifth-power conifold solution space with rank-one
variation on its complete horizontal solution system, and exact
indicial identities. The actual fifth-power
minimal module is proved simple over $\mathbb Q(z)$, with a full
four-dimensional local solution system. The geometric comparison now
retains the degree of simple constituents on the actual resolved
boundary. The general higher transcendence lengths and degree-$r-2$
minimality remain unformalized. A separate
[classical irreducibility argument](docs/fifth-irreducibility-route.md)
states an alternative classical route whose general Fuchs-theory steps remain outside Lean. The formal full Galois-image proof uses the checked solution-field descent route described above.

The update also proves exact homogeneous differential orders $4,5,5$
for all three canonical ordinary fifth-power companions, over both
$\mathbb Q(z)$ and $\mathbb C(z)$. Every rational representative of a
nonzero fifth-power recurrence germ has order four precisely when its
full series is a scalar multiple of the seed; all other representatives
have order five, including finite changes to initial coefficients.
[Complete fifth-power classification](BinomialPowerSums/FifthCompanionOrder.lean).
For arbitrary exponents, the update proves
uniform arithmetic lower bounds on seed differential order, finite
generation by normalized derivatives, and algebraic independence of an
arbitrary single derivative from each distinct seed label. These order
and field results leave the higher prescribed transcendence bases open.

The manuscript, the table below, and the detailed theorem guide use the same revised numbering. The Lean coverage is narrower than the full mathematical statements; the remaining general assertions are stated above and in the theorem guide.

## Theorems

| Manuscript | Formalized statement |
| --- | --- |
| **1.1. Orders and spectra** | The least orders are $m_r$ for every $r\ge1$ and $a_r$ for every $r\ge2$, attained over $\mathbb Q(n)$. The respective integral spectral product divides the leading characteristic polynomial of every recurrence. For a recurrence of least order, the leading characteristic polynomial is a nonzero scalar multiple of the spectral product. [Ordinary order](BinomialPowerSums/OrdinaryOrders.lean) · [Alternating order](BinomialPowerSums/AlternatingOrders.lean) · [Ordinary spectrum](BinomialPowerSums/OrdinaryCharacteristic.lean) · [Alternating spectrum](BinomialPowerSums/MainTheorems.lean) |
| **1.2. Irreducibility** | The monic minimal operator is defined over $\mathbb Q(n)$ and irreducible over $\mathbb C(n)$. It generates the annihilator left ideal of every nonzero complex solution germ. [Principal annihilators](BinomialPowerSums/PrincipalAnnihilator.lean) |
| **1.3. Rational solutions** | The ratio limit gives a rational-linear isomorphism onto the span of $1,\pi^2,\ldots,\pi^{2(q-1)}$, where $q$ is the least order. Its polynomial degree determines denominator growth. Bounded denominators, finitely many denominator primes, global boundedness, and rational diagonality modulo a polynomial characterize the rational multiples of the original sum. [Period isomorphisms](BinomialPowerSums/MinimalPeriodIsomorphism.lean) · [Arithmetic of the degree](BinomialPowerSums/MinimalAperyDegree.lean) · [Boundedness and integer lattices](BinomialPowerSums/MinimalArithmetic.lean) |
| **1.4. Grade, geometric origin and the order bound** | For a nonzero rational solution with ratio limit $P(\pi^2)$, put $J=\deg P$. Every rational representative defines a $G$-function of exact grade $2J$, and its least differential order over $\mathbb Q(z)$ exists and is at least $2J+1$. The differential module $D/DL$ of the monic minimal equation is an iterated extension of subquotients of smooth proper Gauss–Manin modules over $\mathbb Q(z)$. Lean proves the combined statement for ordinary $r\ge1$ and alternating $r\ge2$ in the companion geometry build. [Geometric statement](geometry/BoundaryStrata/GeometricOperator.lean) · [Geometric origin](geometry/BoundaryStrata/GeometricOrigin.lean) · [Boundary resolution](geometry/README.md) · [Grade](BinomialPowerSums/MinimalSolutionGrades.lean) · [Least differential order](BinomialPowerSums/LeastDifferentialOrder.lean) · [First differing coefficient](BinomialPowerSums/FirstDifferenceRoot.lean) |
| **8.3 and Appendix B. The cubic denominators** | The finite-prefix denominator is determined exactly by the two rational initial values. A quadratic transformation gives integrality of the normalized secondary solution at the prime $2$. [Exact denominators](BinomialPowerSums/FranelExactDenominators.lean) · [Secondary transformation](BinomialPowerSums/FranelQuadraticTrace.lean) |
| **Appendix A. Summation certificates** | Every minimal recurrence with rational polynomial coefficients has a unique rational summation certificate. Lean computes its reduced denominator and numerator degree and proves divisibility of the cleared numerator by $k^r$, for both signs. [Certificate theorems](BinomialPowerSums/SummationCertificates.lean) |

At $r=2$, both seeds are the central binomial coefficients. Lean realizes every representative on the finite étale cover obtained by adjoining the branch $(1-4z)^{-1/2}$ to $\mathbb Q(z)$. Here $H^0_{\mathrm{dR}}$ is the kernel of the universal relative derivation. Expansion embeds this cohomology group into $\mathbb Q((z))$, commutes with differentiation, and detects every rational differential annihilator. [Finite étale model](BinomialPowerSums/CentralBinomialGeometry.lean)

For every $r\ge2$, the affine period comparison sends a tuple of relative de Rham classes and its finite-prefix polynomial to the generating series $G$ of the chosen representative. If $L$ is its monic minimal differential operator and $D=\mathbb Q(z)[\partial]$, the induced horizontal quotient is $D/DL$. Evaluation sends the class of $P$ to $PG$ in $\mathbb Q((z))$. When $L$ has order $\mu$, the first $\mu$ derivatives $G,G',\ldots,G^{(\mu-1)}$ form a basis of that span. The same operators give meromorphic germs at every center of the convergence disk, including centers at which their coefficients have poles. [Affine period classes](BinomialPowerSums/AffinePeriodSums.lean) · [Minimal operator quotient](BinomialPowerSums/MinimalOperatorQuotient.lean) · [Comparison of germs](BinomialPowerSums/FormalGermEquivalence.lean) · [Comparison with §11](docs/proof-comparison.md#differential-order-and-geometric-origin)

## Two examples

**A composite exponent.** For $T_6$ the least order is three. Two of its characteristic roots are $(2+\sqrt3)^6$ and $(2-\sqrt3)^6$. Their product is $1$ and their sum is $2702$. The third root is $64$. Thus every recurrence has a leading characteristic polynomial divisible by $(X-64)(X^2-2702X+1)$. This is the alternating entry for $r=6$ in the manuscript’s table in §3. [Checked calculation](BinomialPowerSums/AlternatingSix.lean)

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

## Reproducing the manuscript and computations

The [standalone LaTeX source](paper/binomial-power-sums.tex) contains the
bibliography and all three mathematical figures. The
[paper build instructions](paper/README.md) also describe the exact
certificate checks for both signs through exponent 14. The
[software citation](CITATION.md) identifies both the current proof snapshot
and the earlier revision cited by the manuscript.

## Verification

The boundary resolution has a companion build with a pinned formalization of embedded resolution in characteristic zero. Its audit checks the two combined theorems, including their use of the logarithmic comparison and horizontal residue maps. [Build the geometric application](geometry/README.md)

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
independently. The optional command
`python3 verification/check_signed_sextic_certificate.py` checks every
coefficient of the signed determinant by an independent exact expansion;
the Lean theorem remains the authoritative proof.

The Lindemann–Weierstrass modules adapt Yuyang Zhao’s Mathlib proof to this toolchain. The individual files record their authorship and source revisions. [Upstream proof](https://github.com/leanprover-community/mathlib4/tree/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/NumberTheory/Transcendental/Lindemann) · [Apache 2.0 license](LICENSES/Apache-2.0.txt)
