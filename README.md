# Minimal recurrences and arithmetic of binomial power sums

A Lean 4 formalization accompanying Khai-Hoan Nguyen-Dang’s [manuscript](paper/binomial-power-sums.tex). The ordinary and alternating sequences are

$$
F_r(n)=\sum_{k=0}^{n}\binom{n}{k}^{r},\qquad
T_r(n)=\sum_{k=0}^{2n}(-1)^{n+k}\binom{2n}{k}^{r}.
$$

In the arithmetic results below, $J$ is the largest index with nonzero rational coefficient in the indicated combination of deformation companions. The denominator $D_U(N)$ is the least common multiple of the reduced denominators over a fixed tail up to $N$.

## Proof map

| Manuscript result | Lean formalization |
| --- | --- |
| Recurrence orders | The [telescoping construction](BinomialPowerSums/UpperBounds.lean) gives the rational upper bounds $\lfloor(r+1)/2\rfloor$ and $\lfloor r/2\rfloor$ for the full exponent ranges. [Ordinary order one](BinomialPowerSums/EvenOrders.lean) is excluded over $\mathbb C(n)$ for every $r\ge3$. Exact orders are proved for $F_1,F_2,F_3,F_4$, [$F_5$](BinomialPowerSums/FifthOrder.lean), and $T_2,T_3$. |
| Leading characteristic polynomials | Both [trigonometric products](BinomialPowerSums/SpectralIdentification.lean) have integer coefficients. The root [$2^r$ of every ordinary leading characteristic](BinomialPowerSums/OrdinaryDominantRoot.lean), the [Haar moment representations](BinomialPowerSums/TorusMoments.lean), the [critical values](BinomialPowerSums/CriticalPoints.lean), [angular Hessian](BinomialPowerSums/TorusHessian.lean) and [polynomial moment identity](BinomialPowerSums/MomentIdentity.lean) are formalized. The singular-support step giving divisibility for every recurrence remains open in this formalization. |
| Transfer of annihilators | The [complex polynomial transfer theorem](BinomialPowerSums/ArithmeticTransfer.lean) and its [rational-function version](BinomialPowerSums/RationalTransfer.lean) apply to the actual [ordinary](BinomialPowerSums/ShiftedLifting.lean) and [alternating](BinomialPowerSums/AlternatingShiftedLifting.lean) companions. The admissible companions form a [basis of the complete complex solution space of a common rational recurrence](BinomialPowerSums/CompanionSolutionSpaces.lean), and every rational solution of that recurrence has [unique rational coordinates](BinomialPowerSums/BoundedCompanionLine.lean). |
| Annihilators of minimal solutions | [Polynomial pseudo-division](BinomialPowerSums/OreDivision.lean) and [clearing rational denominators](BinomialPowerSums/RationalOreDivision.lean) give explicit coefficients of a left multiplier. In both families, [every rational-function annihilator of a nonzero solution of a least-width recurrence](BinomialPowerSums/MinimalSolutionTransfer.lean) annihilates the original sum. |
| Ordinary denominator growth | For every $r\ge1$, the common denominator has [exact exponent](BinomialPowerSums/OrdinaryDenominators.lean) $2J\lfloor\log_p N\rfloor$ at every sufficiently large prime. The [logarithmic estimate](BinomialPowerSums/Growth.lean) and the [prime number theorem specialization](BinomialPowerSums/OrdinaryGrowth.lean) give $\log D_U(N)/N\to2J$. |
| Alternating denominator growth | For $0\le J<\lfloor r/2\rfloor$, the [prime and half-prime congruences](BinomialPowerSums/AlternatingDenominators.lean) distinguish the two prime intervals. The [logarithmic estimate](BinomialPowerSums/AlternatingGrowthBounds.lean) has error $O(\sqrt N)$. The [rate](BinomialPowerSums/AlternatingGrowth.lean) is $4J-1$ for $J>0$ and is zero on the scalar line. |
| Denominator filtration | The coefficient-denominator condition in the Fischler–Rivoal filtration has [ordinary](BinomialPowerSums/OrdinaryGrade.lean) and [alternating](BinomialPowerSums/AlternatingGrade.lean) exact grade $2J$, including all rational representatives differing at finitely many indices. |
| Boundedness and integrality | [Bounded denominators, finite denominator-prime support and global boundedness](BinomialPowerSums/BoundedDenominators.lean) each characterize $J=0$ among companion combinations. The gcd on every positive tail is [2 for the ordinary sums](BinomialPowerSums/Denominators.lean) and [$g_r=\prod_{p-1\mid r-1}p$ for the alternating sums](BinomialPowerSums/IntegerLattice.lean), for every $r\ge2$. For odd $r\ge3$, $g_r$ is the [reduced denominator of the Bernoulli number](BinomialPowerSums/Bernoulli.lean) $B_{r-1}$. |
| Apéry limits and geometry | The defining [formal power series](BinomialPowerSums/AperyConstants.lean) and [positivity of their rational coefficients](BinomialPowerSums/PositiveConstants.lean) are proved. The [polynomial-coefficient differential equation](BinomialPowerSums/DifferentialEquation.lean) is proved for all admissible companion combinations, including finite changes. Every rational solution of the alternating cubic recurrence has a [rational ratio limit, zero denominator rate and explicit integral lattice](BinomialPowerSums/CubicApery.lean). The general analytic ratio limits, the geometric origin of the differential operators, and the differential-order bound remain open in this formalization. |

## Verification

The [toolchain](lean-toolchain) pins Lean 4.33.1. The [manifest](lake-manifest.json) fixes Mathlib and the external prime number theorem used by the growth proofs. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
```

The [audit](verification/Audit.lean) visits every declaration in every imported project module and follows its axiom dependencies. It accepts only Lean’s standard propositional extensionality, classical choice, and quotient soundness. A proof containing `sorry` fails the audit. The [verification workflow](.github/workflows/verify.yml) runs on each push.
