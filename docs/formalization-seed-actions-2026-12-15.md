# Seed Galois groups, simultaneous derivatives and signed companions

[Proof revision](https://github.com/KhaiHoanMath/binomial-power-sums/tree/430f6cbe03bf7f2529f4cd4bad0b9452b8b74acb) · [Manuscript](../paper/binomial-power-sums.pdf) · [Lean declarations](../verification/MainResults.lean) · [Theorem guide](revised-results.md)

Write $K=\mathbb C(z)$. A **label** records a family and an exponent $r\ge3$. Lean writes the ordinary label as `Label.ordinary (r-3)` and the alternating label as `Label.alternating (r-3)`. We use $F_r,T_r$ for the seed generating series and $A_{r,j},B_{r,j}$ for the companion generating series, with the seeds at $j=0$. The seed derivative field $\mathcal D$ is generated over $K$ by all derivatives of all labeled seeds.

## A simultaneous family

The following series are algebraically independent over $K$ in a **single** family.

1. Take the seed and its first derivative at each of $F_3,F_4,T_3,F_5,F_7,F_9,\ldots$.
2. At every other label choose one derivative of arbitrary order, allowing order zero.
3. Take every $B_{r,j}$ with $4\le r\le9$ and $0<j<\lfloor r/2\rfloor$. For every $r\ge10$ take the first positive companion and one additional admissible index of your choice. A repeated choice is listed once.

This is `SeedMixture.OddSeeds.through_nine` in [SeedMixtureSchedules](../BinomialPowerSums/SeedMixtureSchedules.lean). The theorem allows infinitely many different choices. Its proof uses a tower of fields. Steps 1 and 2 are independent over $K$ and lie in $\mathcal D$. Step 3 is independent over $\mathcal D$. The same argument applies to every signed schedule described below. The theorem `mixed_rows` in the same file gives a version with both ordinary and alternating companions.

For a finite example, take one observable series

$$
Y=F_3+F_4+T_3+F_5+F_7.
$$

The ten initial derivatives $Y,Y',\ldots,Y^{(9)}$ are algebraically independent. More generally, summing $N$ distinct seeds in step 1 gives at least $2N$ independent initial derivatives. This follows from `OddSeeds.two_per_seed` in [SeedMixtureOddSums](../BinomialPowerSums/SeedMixtureOddSums.lean). The proof recovers each summand inside the differential field of the sum and uses the bound on transcendence degree imposed by a first algebraic differential relation. The bound $2N$ need not be sharp.

## Theorem 1.4 and Section 9

### The representation at zero

For every $r\ge2$, [SeedGaloisOrigin](../BinomialPowerSums/SeedGaloisOrigin.lean) constructs a frame of horizontal solutions for each of the two minimal seed connections. Their dimensions are

$$
d_F(r)=\left\lfloor\frac{(r+1)^2}{8}\right\rfloor,
\qquad d_T(r)=\left\lfloor\frac{r^2}{4}\right\rfloor.
$$

The construction uses the field generated over $K$ by the entries of the fundamental matrix. [SeedGaloisFrame](../BinomialPowerSums/SeedGaloisFrame.lean) restricts the frame to this field. [SeedGaloisDescent](../BinomialPowerSums/SeedGaloisDescent.lean) proves the fixed-field assertion and irreducibility. The conclusions of `ordinary_galois` and `alternating_galois` refer to the differential automorphisms of this generated field over $K$. The representations are faithful, the fixed field is exactly $K$, and the groups contain elements with the following Jordan blocks.

| Family | Block lengths, keeping only positive values | Eigenvalue |
| --- | --- | --- |
| Ordinary | $r-1-2j$ for even $j\ge0$ | $1$ |
| Alternating | $r-1-2j$ for all $j\ge0$ | $(-1)^j$ |

[SeedJordanKernel](../BinomialPowerSums/SeedJordanKernel.lean) gives the formal substitutions with logarithmic increments $2\pi i$ and $\pi i$. The Galois action uses normalized nonzero increments. For the alternating family the base parameter is $z=-x^2$. The local element also sends $x$ to $-x$, and differentiation in $z$ is $-(2x)^{-1}d/dx$. Squaring the turn gives a unipotent of exact index $r-1$ in either family. Its unsquared alternating determinant is $-1$ exactly when $r\equiv4,6\pmod{8}$. See [SeedJordanPowers](../BinomialPowerSums/SeedJordanPowers.lean) and [SeedJordanDeterminant](../BinomialPowerSums/SeedJordanDeterminant.lean).

[SeedJordanFaithful](../BinomialPowerSums/SeedJordanFaithful.lean) proves injectivity of the translation actions for $r\ge3$. From $r=4$ on, the alternating action also contains an independent deck involution.

### Exact groups and larger ranks

* At $r=2$ the two groups are isomorphic to $\mathrm O_1(\mathbb C)$, by [SeedJordanOrthogonalOne](../BinomialPowerSums/SeedJordanOrthogonalOne.lean).
* At $r=3$ the two groups are isomorphic to $\mathrm{SL}_2(\mathbb C)$, by [SeedGaloisCubics](../BinomialPowerSums/SeedGaloisCubics.lean). A constant weighted Wronskian gives determinant one. A nontrivial square-zero variation, interpolation and irreducibility give all transvections in the plane.
* The earlier identifications for the ordinary quartic and fifth-power equations are in [QuarticFullGalois](../BinomialPowerSums/QuarticFullGalois.lean) and [FifthFullGalois](../BinomialPowerSums/FifthFullGalois.lean).

Suppose that a nonzero invariant bilinear form exists. Irreducibility gives nondegeneracy. The longest Jordan chain determines the form up to scale and forces the symmetry sign $(-1)^r$. [SeedJordanForms](../BinomialPowerSums/SeedJordanForms.lean) proves these claims **conditional on existence** of the form.

For odd $r$ and a specified nonzero form $B$, [SeedJordanCriterion](../BinomialPowerSums/SeedJordanCriterion.lean) proves that the image is the full isometry group of $B$ if and only if the following three conditions hold.

1. The image preserves $B$.
2. Some element $g$ has $\operatorname{rank}(g-I)=1$.
3. The unipotent elements act irreducibly.

Here is the argument behind the third condition. On a unipotent orbit, every matrix coefficient of $u^n$ is polynomial in $n$. Remove any finite family of hyperplanes from the available transvection axes. If a linear functional vanishes on the surviving axes, multiply it by the defining linear forms of the hyperplanes. The product vanishes along the original orbit. Polynomial interpolation then proves that the span of the surviving axes is stable under every unipotent. Irreducibility lets one remove the hyperplanes one at a time, retaining a spanning set. The three-hyperplane criterion and generation by symplectic transvections finish the proof. See [SeedGaloisOrbit](../BinomialPowerSums/SeedGaloisOrbit.lean), [SeedGaloisAvoidance](../BinomialPowerSums/SeedGaloisAvoidance.lean) and [SeedGaloisUnipotent](../BinomialPowerSums/SeedGaloisUnipotent.lean).

Condition 3 follows from a block longer than half the dimension. A minimal nonzero subspace stable under all unipotents has translates spanning the representation. Such a block forces each translate to have dimension greater than half the total, so they meet and coincide. This proves the condition for $2\le r\le12$ in the ordinary family and $2\le r\le6$ in the alternating family. A divisibility and block-partition argument covers two additional infinite families, ordinary $r=4p-1$ and alternating $r=2p$ for $p$ prime. See [SeedGaloisLargeBlock](../BinomialPowerSums/SeedGaloisLargeBlock.lean), [SeedJordanPrime](../BinomialPowerSums/SeedJordanPrime.lean) and [SeedJordanTwicePrime](../BinomialPowerSums/SeedJordanTwicePrime.lean).

For even $r$, conditions 1 and 2 give a reflection of determinant $-1$. The general orthogonal image and the missing inputs to the symplectic criterion remain open in Lean.

## Theorem 1.5

For the original ordinary seeds, [Adamczewski, Bell and Delaygue, Theorem 9.8](https://arxiv.org/pdf/1603.04187#page=46) proves algebraic independence over $\mathbb C(z)$ as part of a larger family. Here the questions concern companion series and coefficients from a field containing seed derivatives.

### Repeated alternating indices

Let $S$ be any set of pairs $(r,j)$ with $0<j<\lfloor r/2\rfloor$. At each exponent call the largest selected index terminal. [SignedFreedomSchedule](../BinomialPowerSums/SignedFreedomSchedule.lean) proves algebraic independence of all the corresponding $B_{r,j}$ over $\mathcal D$ under one condition. At each fixed $j\ge2$, at most two exponents have both $(r,j)\in S$ and $(r,\ell)\in S$ for some $\ell>j$.

* There is no restriction at $j=1$.
* There is no limit on the number of terminal rows at any index.
* Selecting one positive index per exponent always qualifies, even for infinitely many exponents.
* All positive rows for exponents $4$ through $9$ qualify. At index two only $8$ and $9$ also occur at a higher index.
* Adding all rows for exponent $10$ would give three such exponents at index two. This is an example outside this criterion.

The proof uses Fourier moments to separate the signed directions, a second calculation with logarithmic moments for the first positive rows, and finite restrictions with auxiliary exponents to fill missing slots. See [SignedFreedomRank](../BinomialPowerSums/SignedFreedomRank.lean), [SignedFreedomLogRank](../BinomialPowerSums/SignedFreedomLogRank.lean) and [SignedFreedomAllFirst](../BinomialPowerSums/SignedFreedomAllFirst.lean).

[SignedFreedomSpaces](../BinomialPowerSums/SignedFreedomSpaces.lean) treats complete rational recurrence spaces at exponents $3,4,5,6,7$ and any two distinct larger exponents. It allows arbitrary rational bases and minimal recurrences. At exponents three through nine the total number of generators is

$$
1+2+2+3+3+4+4=19.
$$

[SignedFreedomGerms](../BinomialPowerSums/SignedFreedomGerms.lean) computes the value fields of finite rational families in the joint span of a schedule and all labeled seeds. Their transcendence degrees are the rational germ ranks. It also gives criteria for membership, inclusion and equality.

### Ordinary coordinates and mixed signs

For fixed $r$, put $X_{r,j}=A_{r,j}/F_r$. For **each distinct ordinary exponent** $r\ge3$, select one nonconstant rational expression with rational coefficients in the $X_{r,j}$. The denominator must be nonzero on evaluation and the numerator must not evaluate to a rational multiple of the denominator. The selected expressions are jointly algebraically independent over $\mathcal D$, by [OrdinarySecondDigitCoordinates](../BinomialPowerSums/OrdinarySecondDigitCoordinates.lean).

The second-digit calculation gives a constraint even for several coordinates at the same exponent. If $P(X)=0$ is a rational polynomial relation in a finite list of these ratios, then for each exponent $r$ separately

$$
\sum_{i:\,r_i=r}(\partial_iP)(X)\,\theta X_{r_i,j_i}=0,
\qquad \theta=z\frac{d}{dz}.
$$

This is [OrdinarySecondDigitDirections](../BinomialPowerSums/OrdinarySecondDigitDirections.lean). [OrdinarySecondDigitField](../BinomialPowerSums/OrdinarySecondDigitField.lean) gives the transfer to the full seed derivative field. The identities alone do not settle arbitrary collections with repeated exponents.

[SignedFreedomMixed](../BinomialPowerSums/SignedFreedomMixed.lean) retains one freely chosen positive signed index per distinct signed exponent with two ordinary companions at each positive index and additional compatible individual ordinary rows. The ordinary exponents may change with the index. The exact compatibility condition is in [CompanionBlocksRotatingCompatible](../BinomialPowerSums/CompanionBlocksRotatingCompatible.lean). [SignedFreedomTowerAnchored](../BinomialPowerSums/SignedFreedomTowerAnchored.lean) gives a mixed extension with repeated signed exponents. These are separate statements with their own hypotheses.

## Theorem 12.1

### Consecutive and nonconsecutive derivatives

For $r\ge3$, let $y$ be **any nonzero solution in the restored logarithmic space** of either seed equation. For every $k\ge0$ the pair $(y^{(k)},y^{(k+1)})$ is algebraically independent over $K$. [SeedGaloisHomogeneous](../BinomialPowerSums/SeedGaloisHomogeneous.lean) proves the assertion in the solution realization. [SeedGaloisTaylorPairs](../BinomialPowerSums/SeedGaloisTaylorPairs.lean) descends it to the original Laurent field for every nonzero complex linear combination of the companions with $0\le j<\lfloor(r+2)/4\rfloor$.

The proof works without the full classical image. Write $v$ for a nonzero solution vector. By irreducibility, its translates span the representation, so we can conjugate the squared local turn to $u$ with $N=u-I$, $N^{d+1}=0$, $w=N^dv\ne0$ and $d=r-2>0$. Evaluation $f$ at the cyclic vector is injective by irreducibility. The conjugates of $f(v)$ and $f(v)'$ along the powers of $u$ are polynomials $p(n),q(n)$, of degrees $d$ and at most $d$. Their coefficients in degree $d$ are $f(w)/d!$ and $f(w)'/d!$.

If $f(v)'/f(v)$ were algebraic, the quotient $q(n)/p(n)$ would have finite range and hence be constant. Comparing the value at zero to the leading coefficients gives $(f(w)/f(v))'=0$, making $w$ proportional to $v$, which is impossible. Now a polynomial relation between $f(v)$ and $f(v)'$ would give a relation on $p,q$. Its highest homogeneous part would force $f(w)'/f(w)$ to be algebraic, contradicting the preceding argument applied to $w$. Horizontality allows iteration at any starting derivative. The proof is in [SeedGaloisHighest](../BinomialPowerSums/SeedGaloisHighest.lean), [SeedMixtureLeading](../BinomialPowerSums/SeedMixtureLeading.lean), [SeedGaloisTwoJets](../BinomialPowerSums/SeedGaloisTwoJets.lean) and [SeedGaloisValues](../BinomialPowerSums/SeedGaloisValues.lean).

For the seed itself, [SeedMixturePairs](../BinomialPowerSums/SeedMixturePairs.lean) proves the stronger assertion with **any two distinct orders**. Lucas descent makes an algebraic derivative quotient rational. After canceling common powers of $z$, the resulting relation contradicts the multiplicity of zero in the indicial polynomial. One arbitrary derivative of every other seed may be retained.

### Infinitely many first derivatives

For $r=2m+3\ge5$, normalize the ordinary coefficients by $2^{rn}$. After applying $(1+\theta)^m$, the coefficients are bounded above and below by positive multiples of $1/(n+1)$. The weighted series diverges logarithmically at the positive boundary, while the original seed has a finite nonzero limit. Their quotient is unbounded but grows more slowly than any negative power of the distance to the boundary. This excludes algebraicity over the field generated by germs analytic across the chosen boundary point.

[SeedMixtureOddDisk](../BinomialPowerSums/SeedMixtureOddDisk.lean) puts the singularity at $1/28$ and retains all lower ordinary seeds and the Dixon seed on the larger disk of radius $1/24$. [SeedMixtureOddLog](../BinomialPowerSums/SeedMixtureOddLog.lean) passes to the logarithmic derivative, since algebraicity of the logarithmic derivative over a differential field would imply algebraicity of every weighted derivative quotient. [SeedMixtureOddRelative](../BinomialPowerSums/SeedMixtureOddRelative.lean) proves that $F_r,F'_r$ remain algebraically independent even over the field of **all derivatives** of these earlier seeds. Iterating the argument and retaining independent seed scalings gives the simultaneous family above.

### Recovering the components of a mixture

Suppose $Y_i=\sum_f U_{f,i}$ for finitely many distinct labels $f$, where each $U_{f,i}$ represents a rational solution germ of its recurrence. Let $d_f$ be the order of the seed differential equation and let $a_f$ be the dimension over $\mathbb Q$ of the projected germ span for that label.

[SeedMixtureSchur](../BinomialPowerSums/SeedMixtureSchur.lean) proves that the simple seed connections are pairwise inequivalent, including pairs of equal rank. [SeedMixtureSeparation](../BinomialPowerSums/SeedMixtureSeparation.lean) proves

$$
K\langle Y_i:i\rangle=K\langle U_{f,i}:f,i\rangle,
$$

where the angle brackets denote differential field generation. [SeedMixtureObserved](../BinomialPowerSums/SeedMixtureObserved.lean) computes the dimension of the **linear** derivative span modulo $K$ as $\sum_f d_f a_f$. In any ordering, the changes of this sum on prefixes prescribe initial jet lengths. Every component derivative is an affine linear expression over $K$ in those jets.

For a single sum with one nonzero germ per label, the exact least homogeneous order over both $\mathbb Q(z)$ and $K$ is $\sum_f d_f$ if the entire series lies in the combined low companion span, and $1+\sum_f d_f$ otherwise. [SeedMixtureOrderFormula](../BinomialPowerSums/SeedMixtureOrderFormula.lean) tests the whole series, so finite changes at the beginning are taken into account.

When the components come from $F_3,F_4,T_3$, [SeedMixtureThree](../BinomialPowerSums/SeedMixtureThree.lean) proves the stronger **transcendence** formula

$$
\operatorname{trdeg}_K K\langle Y_i:i\rangle
=2a_{F_3}+3a_{F_4}-e_4+2\delta_{T_3}.
$$

Here $e_4$ detects whether the quartic seed germ belongs to the projected quartic span and $\delta_{T_3}$ detects a nonzero alternating cubic projection. The field is rational. Applying this formula to successive prefixes gives a transcendence basis in every order, even when the components are supplied only through their sums.

[SeedMixtureCanonical](../BinomialPowerSums/SeedMixtureCanonical.lean) proves linear independence of the full tuple of Theorem 12.1, and of longer blocks with independently chosen starts and a constant coordinate. Algebraic independence of the entire tuple and the exact successive relative transcendence degrees for arbitrary higher exponents remain open.

## Proposition 11.3

Let $D$ be the connection of a minimal scalar annihilator over $\mathbb Q(z)$ for either seed at $r\ge2$. On the cover $z=t^e$ with $e>0$, ask for a full set of logarithmic solutions and nilpotency bound $b$ for the variation of a positive power of the turn. [SeedRamifiedClassification](../BinomialPowerSums/SeedRamifiedClassification.lean) gives the equivalences

| Family | Necessary and sufficient conditions |
| --- | --- |
| Ordinary | $b\ge r-1$ |
| Alternating | $b\ge r-1$ and either $r\le3$ or $e$ is even |

For the alternating family with $r\ge4$, evenness is already forced by the existence of a full system of solutions over this logarithm field. [SeedRamifiedAmbient](../BinomialPowerSums/SeedRamifiedAmbient.lean) transfers that obstruction to larger connections having the seed connection as a subquotient.

[SeedRamifiedSquare](../BinomialPowerSums/SeedRamifiedSquare.lean) and [SeedRamifiedEquivalence](../BinomialPowerSums/SeedRamifiedEquivalence.lean) compare constant normal forms, logarithmic frames and local solutions. [SeedRamifiedSharp](../BinomialPowerSums/SeedRamifiedSharp.lean) gives $r-1$ as the exact least index for both the frame and residue formulations.

The passage to a minimal **geometric degree** still needs a comparison. [SeedRamifiedMiddle](../BinomialPowerSums/SeedRamifiedMiddle.lean) assumes the projective upper bound and a monodromy bound $j+1$ on the actual smooth Gauss–Manin modules in degrees $0<j<r-2$. Under those hypotheses the least smooth degree is $r-2$. [SeedRamifiedProper](../BinomialPowerSums/SeedRamifiedProper.lean) gives the version for proper and logarithmic models. The general positive-degree comparison for smooth varieties remains an explicit hypothesis.

## Lean examples

These examples use the label convention of the theorem index. The first applies the bound for a sum of five seeds. The second allows arbitrary complex coefficients in a two-dimensional alternating Taylor space. The last checks the size of the full signed family through exponent nine.

```lean
import BinomialPowerSums.SeedMixtureOddSums
import BinomialPowerSums.SeedGaloisTaylorPairs
import BinomialPowerSums.SignedFreedomSpaces

open BinomialPowerSums BinomialPowerSums.CompanionJets
open BinomialPowerSums.SeedMixture.OddSeeds
open scoped RatFunc LaurentSeries Classical

-- The labels 0, 1, 2, 3, 4 correspond to F₃, F₄, T₃, F₅, F₇.
example : AlgebraicIndependent (RatFunc ℂ) (fun i : Fin 10 =>
    jet (observation ((Finset.range 5).image labels)) i.val) := by
  have h := two_per_seed (Finset.range 5)
  rw [Finset.card_range] at h
  exact h

-- The first two homogeneous Taylor rows at the alternating exponent six.
example (u : ℕ → ℂ) (hu : u ≠ 0) (c : Fin 2 → ℂ)
    (hc : ∀ n, u n = ∑ j, c j * (Companions.alternatingCompanion 6 j.val n : ℂ))
    (k : ℕ) : AlgebraicIndependent (RatFunc ℂ)
      ![ComplexSeed.jet u k, ComplexSeed.jet u (k+1)] :=
  SeedGalois.alternating_taylor_pair 6 (by decide) u hu ⟨c,hc⟩ k

example : Fintype.card (Σ i : Fin 7, Fin (SignedFreedom.labels i).width) = 19 :=
  SignedFreedom.through_nine_card
```

## Verification

The [proof commit](https://github.com/KhaiHoanMath/binomial-power-sums/commit/430f6cbe03bf7f2529f4cd4bad0b9452b8b74acb) adds 215 modules and registers each in the [library](../BinomialPowerSums.lean) and the [continuation audit](../verification/ContinuationAudit.lean). The [theorem index](../verification/MainResults.lean) includes 76 new checks. The manuscript and dependency pins are unchanged.

| Check on Lean 4.33.1 | Result |
| --- | --- |
| New modules only | 3,812 declaration types and 3,788 bodies rechecked in the kernel |
| [Full project](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49492922361) | 36,763 serialized entries audited across 1,652 modules |
| [Continuation replay](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49492922361/job/152363761813) | 14,999 types and 14,943 bodies across 687 modules |
| [Boundary resolution](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49492922322) | 806 entries in 36 geometry modules audited, with 530 types and 524 bodies rechecked in 21 modules |
| [Individual components](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49492922308) | 36 component builds passed with warnings treated as errors |

The audits allow only `propext`, `Classical.choice` and `Quot.sound`. These checks concern the stated Lean theorems. In particular, a verified implication with a geometric comparison or a group-theoretic hypothesis still requires a proof of that hypothesis for the general application. See the [reproduction instructions](../README.md#verification).
