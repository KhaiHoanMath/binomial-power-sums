# Minimal recurrences and arithmetic of binomial power sums

Lean 4 proofs accompanying Khai-Hoan Nguyen-Dang’s [manuscript](paper/binomial-power-sums.tex). The two sequences are

$$
F_r(n)=\sum_{k=0}^{n}\binom{n}{k}^{r},\qquad
T_r(n)=\sum_{k=0}^{2n}(-1)^{n+k}\binom{2n}{k}^{r}.
$$

Recurrence order is the width of the shifts, after coefficients at both ends are required to be nonzero. Recurrences hold for all sufficiently large indices, and solutions are considered up to equality on a tail. The [main declarations](verification/MainResults.lean) give the Lean entry points for the results below.

## Main theorems

| Manuscript statement | Verified scope |
| --- | --- |
| **1.1.1. Least orders and characteristic polynomials** | Rational telescopers of widths at most $\lfloor(r+1)/2\rfloor$ and $\lfloor r/2\rfloor$ exist throughout the stated ranges. The ordinary orders for $1\le r\le6$ are $1,1,2,2,3,3$. The alternating order is $\lfloor r/2\rfloor$ for every prime and every power of two. Both characteristic products have integer coefficients. [Upper bounds](BinomialPowerSums/UpperBounds.lean) · [Sixth ordinary exponent](BinomialPowerSums/EvenQuadraticOrders.lean) · [Alternating orders](BinomialPowerSums/PrimeAndPowerOrders.lean) · [Integral spectra](BinomialPowerSums/SpectralIdentification.lean) |
| **1.1.2. Irreducibility** | For every ordinary $r\ge1$ and alternating $r\ge2$, the monic minimal operator is defined over $\mathbb Q(n)$ and is irreducible over $\mathbb C(n)$. Each nonzero complex solution germ has this same unique monic minimal annihilator. Every annihilator is a left multiple of it. This proof uses the common companion basis, annihilator transfer and Ore division. [Principal annihilator theorem](BinomialPowerSums/PrincipalAnnihilator.lean) · [Ore multiplication](BinomialPowerSums/OreProduct.lean) · [Hypergeometric exclusion](BinomialPowerSums/Hypergeometric.lean) |
| **1.2.1. Rational solutions** | The bounded rational line and the integer lattice are classified for every exponent $r\ge2$. On the minimal solution space, bounded denominators, finite denominator-prime support, global boundedness and rational diagonality modulo a polynomial each select the seed line. Exact denominator rates hold on every tail. The general identification of all Apéry limits with polynomials in $\pi^2$ is open in this formalization. [Bounded lines, diagonals and lattices](BinomialPowerSums/MinimalArithmetic.lean) · [Growth of all minimal solutions](BinomialPowerSums/MinimalSolutionGrades.lean) · [First ordinary Apéry limit](BinomialPowerSums/FirstApery.lean) |
| **1.3.1. Denominator grade and geometric origin** | Every nonzero rational minimal-solution germ defines, for each rational representative, a $G$-function of exact grade $2J$, where $J$ is its highest nonzero companion index. The differential equation, coefficient height, common-denominator bound and sharpness of the grade are all checked. Geometric origin and the differential-order bound $2J+1$ remain open in this formalization. [Definition and grade theorem](BinomialPowerSums/GFunctions.lean) · [Application to every minimal solution](BinomialPowerSums/MinimalSolutionGrades.lean) |

## Arithmetic of a rational solution

Write an eventual representative as a rational linear combination of the deformation companions, and let $J$ be its highest nonzero index. The common telescoper has the admissible companions as a basis, and a rational-valued germ in their complex span has unique rational coordinates. Every solution of the minimal operator belongs to this span. [Complex basis](BinomialPowerSums/CompanionSolutionSpaces.lean) · [Rational coordinates](BinomialPowerSums/RationalCompanionBasis.lean) · [Inclusion for the minimal operator](BinomialPowerSums/MinimalSolutionTransfer.lean)

Let $D_U(N)$ be the least common multiple of the reduced denominators from any fixed starting index through $N$. The asymptotics distinguish the two families.

| Family | Limit of $\log D_U(N)/N$ | Sharp estimate |
| --- | --- | --- |
| Ordinary | $2J$ | $\log D_U(N)=2J\log\operatorname{lcm}(1,\ldots,N)+O(\log N)$. [Proof](BinomialPowerSums/Growth.lean) |
| Alternating | $0$ for $J=0$, and $4J-1$ for $J>0$ | In positive grade, $\log D_U(N)=(2J-1)\vartheta(2N)+\vartheta(N)+O(\sqrt N)$. Here $\vartheta(x)=\sum_{p\le x}\log p$. [Prime and half-prime valuations](BinomialPowerSums/AlternatingDenominators.lean) · [Estimate](BinomialPowerSums/AlternatingGrowthBounds.lean) |

The integer-valued minimal-solution germs form $\tfrac12\mathbb Z F_r$ and $\tfrac1{g_r}\mathbb Z T_r$, where $g_r=\prod_{p\ \mathrm{prime},\ p-1\mid r-1}p$. For odd $r\ge3$, $g_r$ equals the reduced denominator of $B_{r-1}$. [Ordinary tail gcd](BinomialPowerSums/Denominators.lean) · [Alternating tail gcd](BinomialPowerSums/IntegerLattice.lean) · [Bernoulli denominator](BinomialPowerSums/Bernoulli.lean)

The first nonconstant ordinary companion satisfies $A_{r,1}(n)/F_r(n)\to r\pi^2/6$ for every $r\ge1$. The proof evaluates the quadratic deformation coefficient, bounds the variance of the binomial-power weights, and uses the Basel sum. [Coefficient identity](BinomialPowerSums/HarmonicCoefficient.lean) · [Concentration estimate](BinomialPowerSums/OrdinaryConcentration.lean) · [Limit](BinomialPowerSums/FirstApery.lean)

## Remaining unrestricted order bounds

The formalization excludes ordinary widths one for $r\ge3$ and two for $r\ge5$. Every alternating recurrence has width at least $\varphi(2r)/2$. The characteristic polynomial of every ordinary recurrence vanishes at $2^r$, and every alternating leading characteristic vanishes on the Galois orbit of the dominant value. The paper’s unrestricted divisibility claim also requires detecting the remaining critical values. The real torus measures, their moments, the critical-point equations and the angular Hessians are available for this step. [Ordinary lower bounds](BinomialPowerSums/EvenQuadraticOrders.lean) · [Alternating characteristic roots](BinomialPowerSums/CyclotomicCharacteristics.lean) · [Moment representations](BinomialPowerSums/TorusMoments.lean) · [Critical points](BinomialPowerSums/CriticalPoints.lean) · [Hessians](BinomialPowerSums/TorusHessian.lean)

## Verification

The [toolchain](lean-toolchain) pins Lean 4.33.1. The [manifest](lake-manifest.json) fixes Mathlib and the prime number theorem dependency. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean verification/MainResults.lean
lake env lean verification/Audit.lean
```

The [audit](verification/Audit.lean) follows the axiom dependencies of every declaration exported by every project module. Its allowlist contains propositional extensionality, classical choice and quotient soundness. A proof containing `sorry` fails. The [verification workflow](.github/workflows/verify.yml) also checks that the library imports every proof file.
