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
| **1.1.1. Least orders and characteristic polynomials** | Rational telescopers of widths at most $\lfloor(r+1)/2\rfloor$ and $\lfloor r/2\rfloor$ exist throughout the stated ranges. For every positive $r$, the ordinary least order over $\mathbb C(n)$ is $\lfloor(r+1)/2\rfloor$. The alternating order is $\lfloor r/2\rfloor$ for every prime and every power of two. Both characteristic products have integer coefficients. [Upper bounds](BinomialPowerSums/UpperBounds.lean) · [Unrestricted ordinary order](BinomialPowerSums/OrdinaryOrders.lean) · [Alternating orders](BinomialPowerSums/PrimeAndPowerOrders.lean) · [Integral spectra](BinomialPowerSums/SpectralIdentification.lean) |
| **1.1.2. Irreducibility** | For every ordinary $r\ge1$ and alternating $r\ge2$, the monic minimal operator is defined over $\mathbb Q(n)$ and is irreducible over $\mathbb C(n)$. Each nonzero complex solution germ has this same unique monic minimal annihilator. Every annihilator is a left multiple of it. This proof uses the common companion basis, annihilator transfer and Ore division. [Principal annihilator theorem](BinomialPowerSums/PrincipalAnnihilator.lean) · [Ore multiplication](BinomialPowerSums/OreProduct.lean) · [Hypergeometric exclusion](BinomialPowerSums/Hypergeometric.lean) |
| **1.2.1. Rational solutions** | The bounded rational line and the integer lattice are classified for every exponent $r\ge2$. On the minimal solution space, bounded denominators, finite denominator-prime support, global boundedness and rational diagonality modulo a polynomial each select the seed line. Exact denominator rates hold on every tail. For ordinary sums, the Apéry ratio gives a rational-linear isomorphism from the full minimal solution space to the span of $1,\pi^2,\ldots,\pi^{2(m_r-1)}$. Its polynomial degree determines the denominator growth. [Bounded lines, diagonals and lattices](BinomialPowerSums/MinimalArithmetic.lean) · [Growth of all minimal solutions](BinomialPowerSums/MinimalSolutionGrades.lean) · [Ordinary Apéry isomorphism](BinomialPowerSums/MinimalAperySpace.lean) |
| **1.3.1. Denominator grade and geometric origin** | Every nonzero rational minimal-solution germ defines, for each rational representative, a $G$-function of exact grade $2J$, where $J$ is its highest nonzero companion index. The differential equation, coefficient height, common-denominator bound and sharpness of the grade are all checked. Geometric origin and the differential-order bound $2J+1$ remain open in this formalization. [Definition and grade theorem](BinomialPowerSums/GFunctions.lean) · [Application to every minimal solution](BinomialPowerSums/MinimalSolutionGrades.lean) |

## Arithmetic of a rational solution

Write an eventual representative as a rational linear combination of the deformation companions, and let $J$ be its highest nonzero index. The common telescoper has the admissible companions as a basis, and a rational-valued germ in their complex span has unique rational coordinates. Every solution of the minimal operator belongs to this span. [Complex basis](BinomialPowerSums/CompanionSolutionSpaces.lean) · [Rational coordinates](BinomialPowerSums/RationalCompanionBasis.lean) · [Inclusion for the minimal operator](BinomialPowerSums/MinimalSolutionTransfer.lean)

Let $D_U(N)$ be the least common multiple of the reduced denominators from any fixed starting index through $N$. The asymptotics distinguish the two families.

| Family | Limit of $\log D_U(N)/N$ | Sharp estimate |
| --- | --- | --- |
| Ordinary | $2J$ | $\log D_U(N)=2J\log\operatorname{lcm}(1,\ldots,N)+O(\log N)$. [Proof](BinomialPowerSums/Growth.lean) |
| Alternating | $0$ for $J=0$, and $4J-1$ for $J>0$ | In positive grade, $\log D_U(N)=(2J-1)\vartheta(2N)+\vartheta(N)+O(\sqrt N)$. Here $\vartheta(x)=\sum_{p\le x}\log p$. [Prime and half-prime valuations](BinomialPowerSums/AlternatingDenominators.lean) · [Estimate](BinomialPowerSums/AlternatingGrowthBounds.lean) |

The integer-valued minimal-solution germs form $\tfrac12\mathbb Z F_r$ and $\tfrac1{g_r}\mathbb Z T_r$, where $g_r=\prod_{p\ \mathrm{prime},\ p-1\mid r-1}p$. For odd $r\ge3$, $g_r$ equals the reduced denominator of $B_{r-1}$. [Ordinary tail gcd](BinomialPowerSums/Denominators.lean) · [Alternating tail gcd](BinomialPowerSums/IntegerLattice.lean) · [Bernoulli denominator](BinomialPowerSums/Bernoulli.lean)

## Apéry limits

For each ordinary companion the formalization proves

$$
\lim_{n\to\infty}\frac{A_{r,j}(n)}{F_r(n)}
    =\pi^{2j}[x^{2j}]\left(\frac{x}{\sin x}\right)^r.
$$

The isomorphism on the full rational solution space uses Lindemann's theorem to prove linear independence of the even powers of $\pi$. For the classical secondary solution of Franel's cubic recurrence with $v_0=0$, $v_1=1$, the limit is $\pi^2/24$. [All ordinary companions](BinomialPowerSums/AllApery.lean) · [Full minimal solution space](BinomialPowerSums/MinimalAperySpace.lean) · [Degree and denominator growth](BinomialPowerSums/CanonicalAperySpace.lean) · [Classical Franel example](BinomialPowerSums/ClassicalFranel.lean)

## Proof of the ordinary least order

Fix an eventual polynomial recurrence for $F_r$. At a row of the form $pa+b$, separate the summation index into its base-$p$ digits. Terms with a carry are divisible by $p^r$. At each degree $d<r$, the remaining terms give a homogeneous polynomial in $a$ and $2j-a$, even in the second variable. The recurrence forces its weighted average against $\binom aj^r$ to vanish for every $a>0$. Independence of the normalized centered moments forces that polynomial to vanish identically. At $d=2J$, its pure $(2j-a)^{2J}$ coefficient is a nonzero rational multiple of the recurrence applied to $A_{r,J}$ at row $b$. Every recurrence of $F_r$ therefore annihilates all $m_r$ independent companions. The common telescoper gives the matching upper bound. [Digit expansion](BinomialPowerSums/OrdinaryDigitExpansion.lean) · [Homogeneity](BinomialPowerSums/OrdinaryDigitCoefficients.lean) · [Centered moments](BinomialPowerSums/CenteredMoments.lean) · [Reverse transfer](BinomialPowerSums/ReverseTransfer.lean)

Every alternating recurrence has order at least $\varphi(2r)/2$. This gives the exact order for all prime exponents and all powers of two. For the general composite case the full set of interior characteristic roots remains to be detected for arbitrary recurrences. [Order bounds](BinomialPowerSums/PrimeAndPowerOrders.lean) · [Primitive characteristic roots](BinomialPowerSums/SpectralDescent.lean) · [Torus critical points](BinomialPowerSums/CriticalPoints.lean)

## Verification

The [toolchain](lean-toolchain) pins Lean 4.33.1. The [manifest](lake-manifest.json) fixes Mathlib and the prime number theorem dependency. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean verification/MainResults.lean
lake env lean verification/Audit.lean
```

The [audit](verification/Audit.lean) follows the axiom dependencies of every declaration exported by every project module. Its allowlist contains propositional extensionality, classical choice and quotient soundness. A proof containing `sorry` fails. The [verification workflow](.github/workflows/verify.yml) also checks that the library imports every proof file.

The Lindemann–Weierstrass modules adapt [Yuyang Zhao’s Mathlib proof](https://github.com/leanprover-community/mathlib4/tree/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/NumberTheory/Transcendental/Lindemann) to the pinned toolchain. The file headers preserve authorship, source revisions, and the [Apache 2.0 license](LICENSES/Apache-2.0.txt).
