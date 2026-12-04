# Minimal recurrences and arithmetic of binomial power sums

Lean 4 proofs accompanying Khai-Hoan Nguyen-Dang’s [manuscript](paper/binomial-power-sums.tex). The ordinary and normalized alternating sums are

$$
F_r(n)=\sum_{k=0}^{n}\binom nk^r,\qquad
T_r(n)=\sum_{k=0}^{2n}(-1)^{n+k}\binom{2n}k^r.
$$

Write $m_r=\lfloor(r+1)/2\rfloor$ and $a_r=\lfloor r/2\rfloor$. A recurrence holds for all sufficiently large indices. Its order is its shift width after zero endpoints are removed. The formalization works over $\mathbb C(n)$ and constructs attaining telescopers over $\mathbb Q(n)$. The [theorem index](verification/MainResults.lean) gives the declarations with their full quantifiers.

## Manuscript coverage

| Statement | Lean result |
| --- | --- |
| **1.1.1. Least orders and characteristic polynomials** | The least orders are $m_r$ for $F_r$ at every $r\ge1$ and $a_r$ for $T_r$ at every $r\ge2$. Every recurrence has the respective integral spectral product as a divisor of its leading characteristic polynomial. At least width this gives equality up to a nonzero scalar. [Ordinary order](BinomialPowerSums/OrdinaryOrders.lean) · [Alternating order](BinomialPowerSums/AlternatingOrders.lean) · [Ordinary spectrum](BinomialPowerSums/OrdinaryCharacteristic.lean) · [Alternating spectrum](BinomialPowerSums/MainTheorems.lean) |
| **1.1.2. Irreducibility** | The monic minimal operator is defined over $\mathbb Q(n)$, is irreducible over $\mathbb C(n)$, and generates the full annihilator left ideal. Every nonzero complex solution germ has the same unique monic minimal operator. [Principal generators and factorization](BinomialPowerSums/PrincipalAnnihilator.lean) · [Complex solution spaces](BinomialPowerSums/MainTheorems.lean) |
| **1.2.1. Rational solutions** | In both families the ratio limit identifies the full rational solution space with the span of the indicated powers of $\pi^2$. The degree of its unique limit polynomial gives the denominator growth on every tail. Bounded denominators, finite denominator-prime support, global boundedness, and rational diagonality modulo a polynomial all describe the seed line. Both integral lattices are computed. [Both linear isomorphisms on the actual rational solution spaces](BinomialPowerSums/MinimalPeriodIsomorphism.lean) · [Degree and growth](BinomialPowerSums/MinimalAperyDegree.lean) · [Boundedness and lattices](BinomialPowerSums/MinimalArithmetic.lean) |
| **1.3.1. Differential operators** | For any nonzero rational solution germ with limit polynomial of degree $J$, every rational representative defines a $G$-function of exact grade $2J$. Every nonzero differential operator over $\mathbb Q(z)$ annihilating that representative has order at least $2J+1$. The geometric-origin assertion in the manuscript’s Gauss–Manin sense remains to be formalized. [Exact grade](BinomialPowerSums/MinimalAperyDegree.lean) · [Differential order over the rational-function field](BinomialPowerSums/MinimalDifferentialOrder.lean) · [Rational periods](BinomialPowerSums/MinimalRationalPeriods.lean) |

**Certificate appendix.** For every minimal recurrence in either family, Lean constructs the rational summation certificate and proves uniqueness, the exact reduced denominator, the exact numerator degree, and divisibility of the numerator by $k^r$. The alternating theorem accepts the original normalized recurrence coefficients. [Appendix theorem](BinomialPowerSums/SummationCertificates.lean)

**Geometric origin.** The proved integral representations have rational kernels with denominators nonzero on the closed integration chain. They include the alternating series in the original generating variable, the logarithmic contour normalization, and the polynomial corrections for finite changes. What is still needed for Theorem 1.3.1 is a horizontal algebraic de Rham realization of these relative periods and the comparison placing their minimal differential modules in the stated class of Gauss–Manin subquotients and extensions. [Regular kernels](BinomialPowerSums/RegularPeriodKernel.lean) · [Alternating series in its original variable](BinomialPowerSums/AlternatingRegularPeriod.lean) · [Contour normalization](BinomialPowerSums/CompanionContourPeriods.lean) · [Abstract differential subquotient](BinomialPowerSums/PeriodSubquotient.lean)

## The limit and its arithmetic

For the ordinary companion $A_{r,j}$ and alternating companion $B_{r,j}$ the ratio limits are, respectively,

$$
\pi^{2j}[x^{2j}]\left(\frac{x}{\sin x}\right)^r,
\qquad
\pi^{2j}[x^{2j}]\cos(x)\left(\frac{x}{\sin x}\right)^r.
$$

For the alternating formula the proof passes from the actual deformed finite sum to its Fourier series by Poisson summation, controls the error to order $r$, and isolates the dominant angular slice. For the classical secondary solution of Franel’s cubic recurrence with $v_0=0$ and $v_1=1$, the ratio limit is $\pi^2/24$. [Ordinary coefficients](BinomialPowerSums/AllApery.lean) · [Alternating coefficients](BinomialPowerSums/AlternatingApery.lean) · [Fourier periodization](BinomialPowerSums/FourierPeriodization.lean) · [Franel example](BinomialPowerSums/ClassicalFranel.lean)

Let $D_U(N)$ be the least common multiple of the reduced denominators from any fixed starting index through $N$. If $P_U(\pi^2)$ is the ratio limit of a nonzero solution, write $J=\deg P_U$.

| Family | Limit of $N^{-1}\log D_U(N)$ | Integer-valued germs |
| --- | --- | --- |
| Ordinary, $r\ge2$ | $2J$ | $\frac12\mathbb Z F_r$ |
| Alternating, $r\ge2$ | $0$ if $J=0$, and $4J-1$ otherwise | $\frac1{g_r}\mathbb Z T_r$, with $g_r=\prod_{p-1\mid r-1}p$ over primes $p$ |

For odd $r\ge3$, $g_r$ is the reduced denominator of $B_{r-1}$. The sharper growth estimates have errors $O(\log N)$ in the ordinary family and $O(\sqrt N)$ in the alternating family. [Ordinary growth](BinomialPowerSums/Growth.lean) · [Alternating growth](BinomialPowerSums/AlternatingGrowthBounds.lean) · [Bernoulli denominator](BinomialPowerSums/Bernoulli.lean)

## Three arguments in the formalization

**Ordinary least order.** At a row $pa+b$, separate a summation index into its base-$p$ digits. A carry gives a multiple of $p^r$ in the summand. In each degree below $r$, the other terms give a homogeneous polynomial in $a$ and $2k-a$, even in the second variable. Its average against $\binom ak^r$ vanishes for every $a>0$. Independence of the centered moments forces every coefficient to vanish. In degree $2j$, the coefficient of $(2k-a)^{2j}$ is a nonzero rational multiple of the original recurrence applied to $A_{r,j}$. Thus the recurrence annihilates $m_r$ independent germs. [Digit expansion](BinomialPowerSums/OrdinaryDigitExpansion.lean) · [Centered moments](BinomialPowerSums/CenteredMoments.lean) · [Reverse transfer](BinomialPowerSums/ReverseTransfer.lean)

**Alternating least order.** Use the even row $p+1$ for odd primes. Only the columns $0,1,p,p+1$ survive modulo $p^r$. For a putative signed moment relation in degree $d\le r-2$, these four columns force the polynomial

$$
S-\sum_{2h\le d}c_h(1+X)^{r-2h}(1-X)^{2h},\qquad S=\sum_{2h\le d}c_h,
$$

to be divisible by $X^r$. Its degree is at most $r$. Its derivative vanishes at $-1$, so its $X^r$ coefficient is zero, and evaluation at $-1$ gives $S=0$. The remaining summands have distinct orders of vanishing at $1$, forcing every $c_h=0$. This gives reverse transfer for all admissible companions. The leading homogeneous part of a cleared telescoping certificate then detects each stationary value, and Ore division transfers the characteristic divisor to every annihilator. [Four-column calculation](BinomialPowerSums/SignedSparseRows.lean) · [Polynomial argument](BinomialPowerSums/SignedMobius.lean) · [Reverse transfer](BinomialPowerSums/SignedReverseTransfer.lean) · [Characteristic of an Ore product](BinomialPowerSums/OreSymbol.lean)

**Differential order.** A differential operator of order $\mu$ gives an exact triangular recurrence with first coefficient $P_0(n)$ of degree at most $\mu$. For $J>0$, the new denominator at $n=p$ forces $X^{2J}\mid P_0$ in the ordinary case. In the alternating case the two indices $p$ and $(p+1)/2$ force $X(X-1/2)^{2J-1}\mid P_0$. If $\mu\le2J$, the indicated factor exhausts the degree and $P_0$ has no positive integral root. An analytic power-series solution is then determined by its constant coefficient. Prime residues of the original recurrence show that its seed is also a solution from row zero, forcing proportionality to the seed and contradicting $J>0$. This proves the order bound independently of the geometric-origin assertion. [Euler recurrence](BinomialPowerSums/EulerEquation.lean) · [Prime windows](BinomialPowerSums/DifferentialArithmetic.lean) · [Transfer at the initial rows](BinomialPowerSums/EulerSeedTransfer.lean) · [Order bound](BinomialPowerSums/DifferentialOrderBound.lean)

## Verification

The [toolchain](lean-toolchain) pins Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib and the prime number theorem dependency. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean verification/MainResults.lean
lake env lean verification/Audit.lean
```

The [verification workflow](.github/workflows/verify.yml) checks that the root module imports every proof file. The [axiom audit](verification/Audit.lean) follows the dependencies of every declaration in each project module. It allows propositional extensionality, classical choice, and quotient soundness.

The Lindemann–Weierstrass modules adapt [Yuyang Zhao’s Mathlib proof](https://github.com/leanprover-community/mathlib4/tree/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/NumberTheory/Transcendental/Lindemann) to the pinned toolchain. File headers preserve authorship, source revisions, and the [Apache 2.0 license](LICENSES/Apache-2.0.txt).
