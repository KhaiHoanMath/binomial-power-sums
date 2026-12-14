# Bessel products, formal monodromy, and finite derivative fields

This continuation, dated **15 December 2026**, advances the remaining
arguments of Theorems 1.4, 1.5, and 12.1 and the local comparison needed
for Proposition 11.3. It proves actual formal solution and derivative-field
statements. The general sharp seed-order and geometric minimality claims
remain separate obligations, as specified below.

Throughout the derivative-field sections, $K=\mathbb C(z)$. A rational
sequence represents its eventual-equality germ; its generating series
retains all initial coefficients.

## 1. Complete Bessel bases and the actual companion identities

For every nonnegative integer $r$, every characteristic-zero coefficient
field, and every scalar $\varepsilon$, the formal logarithmic solution
space of

$$
\delta^r y=\varepsilon x y,\qquad
\delta=x\frac{\partial}{\partial x}+\frac{\partial}{\partial L},
$$

has dimension $r$. The formal logarithm is the independent polynomial
variable $L$. The normalized solutions $y_{\varepsilon,j}$, for
$0\le j<r$, have initial logarithmic polynomials $L^j/j!$. They form a
basis of the complete solution space, and differentiation with respect to
the formal logarithm $L$ lowers the basis index. The zero-exponent case is included.

The parameter-series calculation identifies these solutions coefficient
by coefficient with the deformed reciprocal factorials multiplied by
$\exp(tL)$. In a primitive product the factors $\exp(-tL)$ and
$\exp(tL)$ cancel. Consequently the actual products

$$
w_j=\sum_{a+b=j}(-1)^a y_{1,a}y_{\varepsilon,b}
$$

for $0\le j<r$ are log-free, and their factorial restorations have the precise deformed
binomial-row coefficients. In particular, the even primitive $w_{2j}$
restores to the ordinary companion. For the minus sign, its even row
$2n$, multiplied by $(-1)^n$, restores to the normalized alternating
companion. These identities include their initial coefficients and are
proved for every permitted exponent and index.

The moment comparison also identifies every actual entry of the
binomial moment array with the factorial-restored product of the
corresponding Euler derivatives of the Bessel seed series. Thus the
tensor arrays, the formal products, and the sequences are linked by
proved coefficient identities.

The principal files are
[`SeedBesselBasisContinuation`](../BinomialPowerSums/SeedBesselBasisContinuation.lean),
[`SeedBesselParameterContinuation`](../BinomialPowerSums/SeedBesselParameterContinuation.lean),
[`SeedBesselProductContinuation`](../BinomialPowerSums/SeedBesselProductContinuation.lean),
[`SeedBesselCompanionContinuation`](../BinomialPowerSums/SeedBesselCompanionContinuation.lean),
and [`SeedBesselMomentContinuation`](../BinomialPowerSums/SeedBesselMomentContinuation.lean).

## 2. Both restored product spaces have the sharp dimension

In this section the two Bessel factors, their tensor arrays, and all
realization maps are over $\mathbb Q$. Let $\mathcal B_r$ be the normalized Bessel solution space and let $A$ be
the tensor lowering operator. Actual multiplication is injective on
$\operatorname{Sym}^2\mathcal B_r$ for every positive $r$. The proof uses
the already established arithmetic independence of ordinary companion
germs: restoration sends the even primitive products to those companions,
so the images of the bottoms of the symmetric Jordan chains are
independent. Any nonzero kernel of the multiplication map would be stable
under lowering and would meet the kernel of lowering, contradicting that
primitive independence.

Factorial restoration is injective. Therefore the space obtained by applying $\partial_L^r$ to actual
symmetric products and then restoring their factorials has dimension

$$
\dim_{\mathbb Q}\mathcal R_r
=\operatorname{rank}\bigl(A^r|_{\operatorname{Sym}^2\mathcal B_r}\bigr)
=\left\lfloor\frac{(r+1)^2}{8}\right\rfloor.
$$

The main endpoint is
`SeedOrdinaryProductRankContinuation.restoredProductSpace_finrank`.
The proof is in
[`SeedOrdinaryProductRankContinuation`](../BinomialPowerSums/SeedOrdinaryProductRankContinuation.lean),
using the actual multiplication/lowering compatibility in
[`SeedBesselTensorContinuation`](../BinomialPowerSums/SeedBesselTensorContinuation.lean)
and the symmetric-chain argument in
[`SeedSymmetricImageContinuation`](../BinomialPowerSums/SeedSymmetricImageContinuation.lean).

For the minus sign, the odd primitive products must also be retained.
The normalized alternating companions identify the even
primitives, but they do not supply the odd-$x$ branches. The new
[`SeedOddPrimitiveArithmeticContinuation`](../BinomialPowerSums/SeedOddPrimitiveArithmeticContinuation.lean)
proves the required arithmetic independence of odd signed deformation
coefficients. At a prime-shifted row the two Lucas endpoint blocks have
opposite signs; the resulting amplitude is
$-2\binom{r+2j}{r-1}$, which is nonzero. This proves independence of
arbitrary finite families of the odd signed-row germs.

Even-row projection separates these odd primitives from the even ones.
[`SeedAlternatingPrimitiveContinuation`](../BinomialPowerSums/SeedAlternatingPrimitiveContinuation.lean)
therefore proves independence of the primitive images which survive
$A^r$. The chain argument in
[`SeedLowerImageContinuation`](../BinomialPowerSums/SeedLowerImageContinuation.lean)
gives injectivity of multiplication on $\operatorname{im}A^r$ itself;
it does not assume injectivity on the entire signed tensor product.
Factorial restoration then gives

$$
\dim_{\mathbb Q}\mathcal R_r^{-}
=\operatorname{rank}(A^r)
=\left\lfloor\frac{r^2}{4}\right\rfloor.
$$

The endpoint is
`SeedAlternatingProductRankContinuation.restoredAlternatingProductSpace_finrank`
in [`SeedAlternatingProductRankContinuation`](../BinomialPowerSums/SeedAlternatingProductRankContinuation.lean).
Both dimension formulas hold for every positive exponent, including
the zero-dimensional image when $r=1$.

This establishes the product-space dimensions used by the lower-order
argument. To conclude the general sharp order of the minimal scalar seed
operator, one must still prove that a seed annihilator annihilates this
entire space. The global irreducibility and differential-Galois argument
which supplies that propagation has not been replaced by an assumption
disguised as a proof.

### Exact Taylor parts of the restored images

The rational Taylor part of each actual restored image is now classified
as well. For $r\ge2$, its canonical companion indices are exactly

$$
0\le j\le\left\lfloor\frac{r-2}{4}\right\rfloor.
$$

The uniform Lean indexing uses $j<\lfloor(r+2)/4\rfloor$, which also
handles the empty image at $r=1$. The chain-kernel proof identifies the
kernel of differentiation with respect to $L$ in the lowering image with its
surviving primitive bottoms. Injective actual multiplication and
factorial restoration then transport this statement to formal series.

For the ordinary family, `ordinary_taylor_iff` says that a rational
coefficient series belongs to the restored image exactly when it is a
rational linear combination of these canonical companions. For the
alternating family, `alternating_log_free_iff` first identifies the
whole log-free space in the variable $x$, including its odd branches.
The separate `alternating_taylor_iff` imposes vanishing of every odd
$x$ coefficient, applies the normalized even pullback, and obtains
exactly the same companion-index cutoff in the original variable.

These statements are in
[`SeedChainKernelContinuation`](../BinomialPowerSums/SeedChainKernelContinuation.lean),
[`SeedRestoredTaylorContinuation`](../BinomialPowerSums/SeedRestoredTaylorContinuation.lean),
and [`SeedAlternatingTaylorContinuation`](../BinomialPowerSums/SeedAlternatingTaylorContinuation.lean).
They establish the canonical Taylor criterion **inside the actual
restored product images**. Identifying those images with the complete
solution spaces of the minimal scalar seed operators remains the
global propagation problem stated above.

## 3. Exact derivative fields of arbitrary finite quartic families

Let $V_4$ be the two-dimensional rational space of ordinary quartic
recurrence germs, and let $S=\mathbb Q F_4$ be its seed line. For an
arbitrary finite family of rational representatives $U=(u_i)$ with germs
in $V_4$, put

$$
W_U=\operatorname{span}_{\mathbb Q}\{[u_i]\},\qquad
d_U=\dim_{\mathbb Q}W_U,\qquad
e_U=\dim_{\mathbb Q}(W_U\cap S).
$$

Write $E_U$ for the field over $K$ generated by **every derivative** of
every $G_{u_i}$. Lean proves that $E_U$ is a rational function field and

$$
\operatorname{trdeg}_K E_U=3d_U-e_U.
$$

The classification includes dependent families, zero germs, empty
families, and arbitrary changes to finitely many initial coefficients.

| Rational germ span | $d_U$ | $e_U$ | Complete derivative-field degree |
| --- | ---: | ---: | ---: |
| Zero | 0 | 0 | 0 |
| The nonzero seed line | 1 | 1 | 2 |
| A nonseed line | 1 | 0 | 3 |
| The complete quartic space | 2 | 1 | 5 |

A representative of a nonzero seed-line germ has two algebraically
independent initial jets, which generate its whole derivative field.
A representative of a nonseed germ has three such initial jets. If
$u,v$ are any rational basis of $V_4$ and $u$ is chosen outside the seed
line, then

$$
G_u,\quad G_u',\quad G_u'',\quad G_v,\quad G_v'
$$

are five algebraically independent rational generators of the complete
quartic derivative field. The file constructs the corresponding
isomorphism from the fraction field of the polynomial algebra in these
five variables.

The treatment of representatives matters. A finite-prefix change to a
scalar seed can increase its least homogeneous differential order while
leaving its complete derivative field unchanged. Its generating series
changes by a polynomial in $K$, and all derivatives of that polynomial
are also in $K$. The field formula uses the germ span; it does not
confuse this with the previously proved exact-representative criterion
for homogeneous differential order.

For nested germ spans $W_U\subseteq W_V$, Lean also proves

$$
\operatorname{trdeg}_{E_U}E_V
=(3d_V-e_V)-(3d_U-e_U).
$$

Every injectively ordered finite adjunction is covered. At each step,
the specified number of initial derivatives is algebraically independent
over the field containing **all derivatives of every earlier row**, and
forms a transcendence basis of that relative extension. Dependent
adjunctions contribute zero. This order-dependent transcendence-basis
statement is distinct from the separate assertion that the whole field
admits rational coordinates.

For example, adjoining a nonzero seed-line representative first gives
increments $2,3$ when the next germ is independent of it. Adjoining a
nonseed representative first gives increments $3,2$ for an independent
second germ. Both orders give total degree five. Adding any germ already
in the preceding span gives increment zero, even if its chosen rational
representative has a different finite prefix.

The main files are
[`RationalGermDerivativeFields`](../BinomialPowerSums/RationalGermDerivativeFields.lean),
[`QuarticRepresentativeDerivativeFields`](../BinomialPowerSums/QuarticRepresentativeDerivativeFields.lean),
[`QuarticRepresentativeSpanClassification`](../BinomialPowerSums/QuarticRepresentativeSpanClassification.lean),
[`QuarticRepresentativeBasisCoordinates`](../BinomialPowerSums/QuarticRepresentativeBasisCoordinates.lean),
and [`QuarticRepresentativeDerivativeTower`](../BinomialPowerSums/QuarticRepresentativeDerivativeTower.lean).
The endpoints include `family_trdeg_rank_formula`, `family_rational`,
`pairRationalEquiv`, `relative_trdeg`, and
`successive_transcendenceBasis`.

## 4. Arbitrary finite interleavings of three recurrence families

The alternating cubic recurrence-germ space is one-dimensional. Let
$\delta_U$ equal one when the selected alternating-cubic germs have
nonzero span, and zero otherwise. For any finite mixture of quartic and
alternating-cubic representatives, the complete derivative field is
rational of degree

$$
3d_U-e_U+2\delta_U.
$$

This uses the proved independence of the two Dixon seed derivatives over
the complete quartic derivative field. The field descriptions are actual
Laurent-series fields; no automorphism-extension hypothesis is inserted.

The mixed formula holds for every prefix in an arbitrary interleaving
of the two families. Its successive differences are the exact relative
transcendence degrees. The corresponding initial derivative blocks form
successive transcendence bases, and their lengths sum to the total
degree. The first nonzero alternating-cubic germ contributes two;
further rows in that one-dimensional germ space contribute zero.

The files
[`QuarticDixonDerivativeFields`](../BinomialPowerSums/QuarticDixonDerivativeFields.lean)
and [`QuarticDixonDerivativeTower`](../BinomialPowerSums/QuarticDixonDerivativeTower.lean)
provide `mixed_family_rational`, `mixed_relative_trdeg`,
`mixed_exact_increments`, `mixed_successive_transcendenceBasis`, and
`mixed_sum_lengths`.

The ordinary cubic family can also be included, with no restriction on
the order of the three kinds of rows. Let $d_3$ be the rational germ-span
dimension of the ordinary cubic rows, let $d_4,e_4$ be the quartic
dimensions defined above, and let $\delta$ indicate a nonzero
alternating-cubic germ span. The joint complete derivative field is
rational of degree

$$
2d_3+3d_4-e_4+2\delta.
$$

The proof first uses the previously established eleven-jet theorem for
the complete three-family field. The four ordinary-cubic coordinates
are then proved algebraically independent over the field containing
all quartic and Dixon derivatives. Changes of rational germ basis,
including arbitrary rational finite prefixes, transport that independence
to every finite independent cubic family. Choosing a basis internally
handles arbitrary finite dependent input families as well.

At every prefix of any injectively ordered collection, the same formula
gives the degree of the field containing all derivatives of that prefix.
Its successive differences give the exact relative degrees. Taking
that many initial jets of each row gives a complete transcendence basis
of the final field, and the lengths sum to the displayed total degree.
In the complete three-family case the dimensions are $d_3=d_4=2$,
$e_4=\delta=1$, giving eleven coordinates. The rationality theorem and
the ordered initial-jet transcendence-basis theorem are separate
assertions; the latter does not assert that each prescribed basis is
itself a set of rational generators.

These statements are in
[`CubicQuarticDixonDerivativeBase`](../BinomialPowerSums/CubicQuarticDixonDerivativeBase.lean),
[`CubicRepresentativeDerivativeFields`](../BinomialPowerSums/CubicRepresentativeDerivativeFields.lean),
[`ThreeFamilyDerivativeFields`](../BinomialPowerSums/ThreeFamilyDerivativeFields.lean),
and [`ThreeFamilyDerivativeTower`](../BinomialPowerSums/ThreeFamilyDerivativeTower.lean).
The public endpoints in `ThreeFamilyDerivativeFields` include
`family_rational`, `degree_eq_rank_formula`, `relative_trdeg`,
`exact_increments`, `successive_transcendenceBasis`, and `sum_lengths`.

## 5. Complete formal local comparison for nilpotent residues

Let $R$ be any rational algebra, including a noncommutative matrix
algebra, and let $A(x)\in R[[x]]$ have nilpotent constant term $N$.
Lean constructs the unique normalized invertible gauge

$$
P(0)=1,\qquad \delta P=A P-PN.
$$

At coefficient $n>0$, the equation is solved by inverting
$n-\operatorname{ad}(N)$. Nilpotence of the commutator gives a finite
inverse. The construction uses ordinary well-founded mathematical
recursion and is checked by the same serialized-declaration audit as
the other modules.

In the complete ring $R[L][[x]]$, with $\delta x=x$ and $\delta L=1$,
the fundamental element (a matrix when $R$ is a matrix algebra)

$$
\Phi(x,L)=P(x)\exp(NL)
$$

is an invertible fundamental solution. Every $R$-valued solution is uniquely
$\Phi c$, with $c$ its value at $(x,L)=(0,0)$. No completeness of a
chosen list of solutions is assumed.

Translation $\tau:L\mapsto L+1$ is an actual differential ring
automorphism, and

$$
\tau\Phi=\Phi\exp N,\qquad
(\tau-1)^q(\Phi c)=\Phi(\exp N-1)^q c.
$$

The finite exponential factors as $\exp N-1=NQ(N)$, where $Q(N)$ is a
commuting unit. Consequently

$$
(\tau-1)^qY=0\quad\Longleftrightarrow\quad N^qY(0,0)=0
$$

for every formal solution $Y$. In particular, the variation vanishes to
order $q$ on **all** solutions exactly when $N^q=0$; every failure of
that bound has an actual solution witness.

The invariant solutions are exactly the log-free Taylor solutions.
They have the precise description $P(x)c$ with $Nc=0$. For each such
initial value there is one and only one Taylor solution. These results
give both the complete formal local solution space and its full
filtration by kernels of powers of variation.

The seven modules are
[`FormalNilpotentGauge`](../BinomialPowerSums/FormalNilpotentGauge.lean),
[`FormalNilpotentLogarithm`](../BinomialPowerSums/FormalNilpotentLogarithm.lean),
[`FormalNilpotentFundamental`](../BinomialPowerSums/FormalNilpotentFundamental.lean),
[`FormalNilpotentSolutions`](../BinomialPowerSums/FormalNilpotentSolutions.lean),
[`NilpotentExponentialBlocks`](../BinomialPowerSums/NilpotentExponentialBlocks.lean),
[`FormalNilpotentMonodromy`](../BinomialPowerSums/FormalNilpotentMonodromy.lean),
and [`FormalNilpotentTaylor`](../BinomialPowerSums/FormalNilpotentTaylor.lean).
The main endpoints are `existsUnique_gauge`, `existsUnique_solution`,
`iterate_variation_eq_zero_iff`, `monodromy_bound_iff`,
`translation_fixed_iff_taylor`, and `existsUnique_taylor_solution`.

This is a formal algebraic comparison for nilpotent-residue systems.
It does not identify $\tau$ with analytic continuation around a puncture
of a geometric family, prove convergence of the formal gauge, or supply
the Hodge-theoretic bound for arbitrary smooth projective realizations.
Those are the remaining geometric inputs to the sharp minimal-degree
argument of Proposition 11.3.

## 6. A joint quartic/fifth-power local action

The quartic equation is ordinary at the fifth-power conifold. The new
ordinary-point construction supplies its complete log-free fundamental
system in the actual fifth conifold field. The conifold logarithm
translation fixes **every** solution of this quartic system.

The direct-sum solution ring is generated by the entries of the two
fundamental matrices and their inverse matrices. The actual origin/conifold
comparison transports the conifold action to this joint origin ring
and then to its fraction field. The resulting differential automorphism
is nonidentity and fixes every quartic horizontal functional. The proof
does not assume that the comparison preserves a preselected quartic
basis: it uses the complete local solution classification after
transporting each functional.

The endpoint is
`QuarticFifthJoint.exists_supported_field_automorphism` in
[`QuarticFifthJointTurn`](../BinomialPowerSums/QuarticFifthJointTurn.lean).
Its construction uses
[`OrdinaryPointFundamental`](../BinomialPowerSums/OrdinaryPointFundamental.lean),
[`QuarticAtFifthConifold`](../BinomialPowerSums/QuarticAtFifthConifold.lean),
[`QuarticAtFifthConifoldModule`](../BinomialPowerSums/QuarticAtFifthConifoldModule.lean),
[`DifferentialDirectSum`](../BinomialPowerSums/DifferentialDirectSum.lean),
and [`QuarticFifthJointComparison`](../BinomialPowerSums/QuarticFifthJointComparison.lean).

The actual field inclusion also supports an unconditional extension
theorem. If $\iota:E_5\hookrightarrow E_{4,5}$ denotes the constructed
embedding of the standalone fifth-power solution field into the joint
fraction field, every differential $K$-automorphism $\sigma$ of $E_5$
extends to a differential $K$-automorphism $\widehat\sigma$ of $E_{4,5}$
satisfying $\widehat\sigma\circ\iota=\iota\circ\sigma$. The proof verifies
generation by the actual fundamental system and proves that the joint
field has exactly the complex constants before applying the repository's
general differential extension theorem.

This endpoint is
`QuarticFifthJoint.Origin.exists_fifth_automorphism_extension` in
[`QuarticFifthJointField`](../BinomialPowerSums/QuarticFifthJointField.lean),
using the generated fraction-field result in
[`DifferentialFractionGeneration`](../BinomialPowerSums/DifferentialFractionGeneration.lean).

The supported turn fixes the complete **homogeneous** quartic solution
field. The extension theorem supplies a lift of every fifth-power
automorphism; its general lifts may act on the quartic factor. Identifying
the full relative symplectic group, controlling all particular quartic
companions, and proving unrestricted joint companion derivative
independence remain further steps.

## 7. Literature and the remaining proof boundaries

The coefficient construction of the formal gauge is the nilpotent case
of the nonresonant regular-singular normalization discussed in
M. van der Put, *Galois properties of linear differential equations*,
Proposition 5.2 ([paper](https://www.numdam.org/item/AFST_2004_6_13_3_459_0.pdf)).
The Lean proof includes the construction, uniqueness, and formal
solution-space classification rather than taking that result as an axiom.

For the global Bessel argument, Fresán, Sabbah, and Yu,
*Hodge theory of Kloosterman connections*, Proposition 2.7
([published-version preprint](https://arxiv.org/abs/1810.06454v5)),
proves irreducibility of the symmetric powers using the classical
Kloosterman differential Galois groups. That global argument remains
distinct from the arithmetic proof of actual product-space injectivity.

The geometric nilpotence bound needed for sharp middle degree belongs
to the setting of Katz, *Nilpotent connections and the monodromy theorem*,
Theorems 14.1 and 14.3, for proper and open smooth families respectively
([paper](https://web.math.princeton.edu/~nmk/old/nilpconn.pdf)).
The [preceding monodromy audit](middle-degree-monodromy-audit-2026-12-14.md)
explains why a finite filtration by geometric constituents alone does
not supply the bound on the whole extension.

| Main result | Remaining general formalization |
| --- | --- |
| Theorem 1.4 | Propagation from a scalar seed annihilator to the full restored product space; sharp minimal seed orders, simplicity, full classical Galois groups, and the canonical homogeneous-solution criterion for all exponents. The general `SeedSolutionSpan` input remains. |
| Theorem 1.5 | Arbitrary prescribed simultaneous collections containing every intermediate companion across both signs and all exponents. The joint homogeneous local action is an additional ingredient, with the scope stated above. |
| Theorem 12.1 | Complete derivative bases and exact successive relative degrees for arbitrary higher-exponent collections. Arbitrary finite interleavings of ordinary cubic, ordinary quartic, and alternating-cubic families are covered here, including dependent families and finite-prefix changes; finite fifth-power families were covered previously. |
| Proposition 11.3 | The geometric local-monodromy comparison and exclusion of all lower-degree realizations needed to prove sharp degree $r-2$. The formal nilpotent-residue comparison is now available; the existing finite projective filtration remains the unconditional general geometric statement. |

## Verification

This continuation adds **41 proof modules**. The root library imports
all **1,309 proof modules** (1,310 including the root module). Every
new module has an explicit target in the continuation kernel audit.

The required checks are the complete
source build with warnings treated as errors, manuscript entry points,
serialized axiom dependencies, independent kernel checking of every new
declaration type and body, and the separate geometry build. The audit
rejects project axioms, unsafe declarations, and partial declarations;
the permitted logical dependencies are `propext`, `Classical.choice`,
and `Quot.sound`.

```sh
lake --wfail build
lake env lean -DwarningAsError=true verification/MainResults.lean
lake env lean -DwarningAsError=true verification/Audit.lean
lake env lean -DwarningAsError=true verification/ContinuationAudit.lean
```

### Recorded validation

All required jobs passed on the checked source snapshot
[`8ec20da1db69`](https://github.com/KhaiHoanMath/binomial-power-sums/commit/8ec20da1db69c59fced34732b3e5d4a30ab93804).
The published Lean sources and build workflow match that snapshot byte
for byte; the release additionally updates the explanatory documents and
citation metadata.

| Check | Result |
| --- | --- |
| Complete warning-free source build and manuscript entry points | Passed |
| Repository-wide serialized declaration audit | 30,222 entries in 1,310 modules; 30,156 distinct declaration names |
| Independent continuation kernel replay | 8,458 declaration types and 8,435 bodies in 345 modules; 8,450 distinct names |
| Complete component builds | All eight passed |
| Geometry declaration audit | 785 entries in 36 modules |
| Independent geometry kernel replay | 509 types and 503 bodies in 21 selected geometry modules |

The complete logs are retained by GitHub Actions:
[core build and audits](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49360012130),
[component builds](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49360011969),
and [geometry verification](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49360011992).

The component workflow also records source and compiled-object hashes
for the actual import closure of each successful component. Its artifacts
are produced only after that component has compiled successfully.

The toolchain remains Lean **4.33.1**, with Mathlib pinned to
`0df444a360eaa60ab8c11dca51a86af692955474` and the Laguerre dependency
to `c363daf4b1200772b7f1cc3b0663be3fdde23c89`. The
[software citation](../CITATION.md) identifies the checked source revision;
the [theorem index](../verification/MainResults.lean) displays the actual
Lean statements and any hypotheses.
