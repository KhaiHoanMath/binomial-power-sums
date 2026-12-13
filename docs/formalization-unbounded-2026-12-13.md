# Unbounded coincident families and the actual higher modules

This update continues the [earlier formalization](formalization-continuation-2026-12-13.md).
It gives one jointly independent selection with infinite coincident
multiplicity at every positive index in both families simultaneously.
It also proves simplicity
of the actual fifth-power derivative module over the complex parameter
field and smoothness of both literal torus hypersurfaces for every $r\ge2$.
The unrestricted assertions of Theorems 1.5 and 12.1 and Proposition 11.3
are still not all formalized.

## One simultaneous selection at every positive index

Let $K_{\rm seeds}$ be the field generated over $\mathbb C(z)$ by every
derivative of both seed families for $r\ge3$. There are strictly
increasing exponent sequences $e_j^+(i)$ and $e_j^-(i)$, for all
$j\ge1$, such that

$$
j<\left\lfloor\frac{e_j^+(i)+1}{2}\right\rfloor,
\qquad
j<\left\lfloor\frac{e_j^-(i)}2\right\rfloor,
$$

and the single collection

$$
\{\mathcal A_{e_j^+(i),j}:j\ge1,\ i\ge0\}
\;\cup\;
\{\mathcal T_{e_j^-(i),j}:j\ge1,\ i\ge0\}
$$

is algebraically independent over $K_{\rm seeds}$. Here $\mathcal A$
and $\mathcal T$ denote the generating series of the canonical
ordinary and alternating companions. All selected exponents are at
least three. The choices are simultaneous in every positive index,
and each index occurs infinitely often in each family.

The public declaration is
[`Coincident.AllIndices.all_companions_over_all_seed_derivatives`](../BinomialPowerSums/CoincidentAllIndices.lean).
`exponents_strictMono` and `exponents_admissible` certify the selections;
`all_seeds_independent` adjoins all seed values over $\mathbb C(z)$.
The corollary `arbitrary_finite_pattern` allows any finite prescribed
list of families and positive companion indices, with any repetitions.
It chooses admissible exponents for which the entire list is jointly
independent.

The final selection uses a general field-theoretic lemma, proved in
[`AlgebraicSelection`](../BinomialPowerSums/AlgebraicSelection.lean).
The algebraic closure of a finitely generated algebra has finite
transcendence degree, so it cannot contain an infinite independent
candidate family. At each stage one can therefore choose a candidate
transcendental over all previous choices. Independent finite prefixes
give an independent infinite sequence. Enumerating the family, index
and multiplicity labels makes the choices simultaneous. Finally,
taking increasing subsequences within each label preserves independence.
The fixed-index candidate theorems are proved below.

**The exponent sequences are selected.** Independence for every
prescribed admissible exponent list remains unproved; the new theorem
places no restriction on the finite pattern of families and indices.

## An infinite family at the same first index

Write

$$
K_{\rm seeds}=\mathbb C(z)
 \bigl(F_r^{(a)},T_r^{(a)}:r\ge3,\ a\ge0\bigr),
\qquad
\mathcal A_{r,j}(z)=\sum_{n\ge0}A_{r,j}(n)z^n.
$$

There is a strictly increasing sequence of integers
$e_0<e_1<\cdots$, all at least five, for which

$$
\mathcal A_{3,1},\quad\mathcal A_{4,1},\quad
\mathcal A_{e_0,1},\quad\mathcal A_{e_1,1},\quad\ldots
$$

are algebraically independent over $K_{\rm seeds}$.
The sequence is selected from the actual integer exponents; the theorem
has no unproved rank or independence hypothesis.

The entry point is
[`Coincident.SelectedInfinite.ordinary_over_all_seed_derivatives`](../BinomialPowerSums/CoincidentSelectedInfinite.lean).
The finite formulation `arbitrarily_many_coincident_first` gives, for
every natural number $N$, an injective map $e:\{0,\ldots,N-1\}\to\mathbb N$
and algebraic independence of the $N$ actual first companions.
`all_seeds_independent` adjoins every ordinary and alternating seed and
uses the scalar field $\mathbb C(z)$.

The theorem `with_all_seeds_and_mixed_tails` also includes one alternating
first companion and two ordinary and two alternating companions at each
higher index, subject to the displayed admissibility inequalities in
its Lean statement. Its infinitely many coincident ordinary first
companions all belong to the same selected sequence.

**The distinction from the full theorem is the quantifier on the
exponents.** This result supplies a sequence. It does not establish
algebraic independence for every prescribed finite or infinite sequence.

### The arithmetic criterion

For rational power series, the uniform prime-digit law is

$$
p[z^n]h\equiv
\begin{cases}
[z^{n/p}]h,&p\mid n,\\
0,&p\nmid n,
\end{cases}
\pmod p,
\qquad 0\le n<p^2,
$$

for all sufficiently large primes, interpreted through the checked
$p$-adic integrality conditions. The family of series satisfying this
law is a rational vector space.
[`CoincidentRationalDigitLaw`](../BinomialPowerSums/CoincidentRationalDigitLaw.lean)
checks closure and the first nonintegral coefficient of each nonzero
member.

[`Coincident.HarmonicDigits.digit_independent_of_linearIndependent`](../BinomialPowerSums/CoincidentDigitIndependence.lean)
proves that a rationally linearly independent family in this space is
algebraically independent over $K_{\rm seeds}$. The index type can be
infinite. For a finite subfamily, elimination by the least nonzero
coefficient gives distinct prime jumps. The prime-window criterion
then proves successive transcendence; finite restriction proves the
infinite statement.

This is an implication with a genuine linear-independence input.
The following argument supplies that input for an infinite selection
of the actual harmonic corrections.

### Central binomial coefficients and infinite rank

Put $H_n=\sum_{k=1}^n1/k$ and define

$$
q_r(z)=\frac{\displaystyle\sum_{n\ge0}\sum_{k=0}^n
 \binom nk^r(H_n-H_k)z^n}{F_r(z)},\qquad h_r=rq_r.
$$

Let $M_n=\binom n{\lfloor n/2\rfloor}$.
[`CoincidentCentralBounds`](../BinomialPowerSums/CoincidentCentralBounds.lean)
proves

$$
M_aM_b<M_{a+b}\qquad(a,b>0)
$$

by retaining two positive terms in Vandermonde's identity. It also
proves strict growth of $M_n$ for $n\ge1$.

For each fixed $n>0$, the actual coefficients satisfy

$$
\frac{[z^n]q_r}{M_n^r}\longrightarrow
c_n:=\sum_{\substack{0\le k\le n\\\binom nk=M_n}}(H_n-H_k)>0
\qquad(r\longrightarrow\infty).
$$

The numerator has this limit by a finite sum of exponential terms.
The quotient is handled by induction on $n$: every nontrivial
convolution term has exponential scale $M_aM_b<M_n$.
[`CoincidentHarmonicAsymptotics`](../BinomialPowerSums/CoincidentHarmonicAsymptotics.lean)
proves the quotient recurrence, its limit, and strict positivity of
$c_n$.

For $r\ge5$, set

$$
B_r=h_r-(r-3)h_4+(r-4)h_3.
$$

For each $n\ge2$, subtraction of the two reference terms preserves

$$
\frac{[z^n]B_r}{rM_n^r}\longrightarrow c_n>0.
$$

[`CoincidentHarmonicAffine`](../BinomialPowerSums/CoincidentHarmonicAffine.lean)
checks this passage. A general
[exponential-growth lemma](../BinomialPowerSums/ExponentialLinearIndependence.lean)
proves linear independence of functions with nonzero asymptotic leading
terms at distinct positive exponential scales: in a nonzero finite
relation, divide by the largest scale and take the limit.

Applying this lemma to the coefficient rows of $B_r$ shows that their
span has infinite dimension. Consequently the span of the actual
columns $B_5,B_6,\ldots$ cannot be finite dimensional.
[`CoincidentHarmonicRank`](../BinomialPowerSums/CoincidentHarmonicRank.lean)
selects infinitely many linearly independent columns. Passing to a
subsequence makes the exponents strictly increasing. This is an
existence proof; it does not provide a numerical formula for the
selected exponents.

### Recovering the companions

The prime operation on normalized companion differences gives a
parabolic coordinate for the reference exponent four and a linear
coordinate with velocity $B_r$ for each further exponent. Polynomial
relations persist along this flow. Their highest weighted part cannot
vanish, because the selected $B_r$ are algebraically independent.

[`CoincidentAffineFamily`](../BinomialPowerSums/CoincidentAffineFamily.lean)
proves the family version of this argument.
[`CoincidentFamilyRecovery`](../BinomialPowerSums/CoincidentFamilyRecovery.lean)
then adjoins the original cubic companion and performs the invertible
change back to the original companion series. The result above is
therefore about the original $\mathcal A_{r,1}$, with all seed derivatives
in the coefficient field.

## Every fixed positive companion index

For every integer $j\ge1$ there is a strictly increasing sequence
$e_j(0),e_j(1),\ldots$ such that

$$
j<\left\lfloor\frac{e_j(i)+1}{2}\right\rfloor,\qquad
\{\mathcal A_{e_j(i),j}:i\ge0\}
\quad\hbox{is algebraically independent over }K_{\rm seeds}.
$$

The inequality places every row inside the canonical recurrence range.
The chosen sequence is a sufficiently far tail of the first-index
exponent sequence; `exponents_bound` proves $e_j(i)\ge i+2j+5$.

[`Coincident.EveryIndex.arbitrarily_many_at_every_positive_index`](../BinomialPowerSums/CoincidentEveryIndex.lean)
gives the finite statement for every pair $(j,N)$ with $j>0$.
`ordinary_over_all_seed_derivatives` is the infinite statement, and
`all_seeds_independent` adjoins every seed over $\mathbb C(z)$.

For $j\ge2$, the relevant prime operation uses the scale $p^{2j-1}$
on the coefficient block $p+n$. The product rule follows because two
indices in that block cannot both reach $p$. Raising the scale kills
the harmonic velocities, so the flow is linear. The same independent
harmonic family then proves independence of the cancelling coordinates.
The original reference companion is recovered using its larger prime
jump. See [weighted prime blocks](../BinomialPowerSums/WeightedPrimeBlocks.lean),
[the partial-flow theorem](../BinomialPowerSums/PartialPrimeFlow.lean),
[the actual coordinates](../BinomialPowerSums/CoincidentHigherCoordinates.lean),
and [recovery](../BinomialPowerSums/CoincidentHigherRecovery.lean).

The mixed theorem `with_all_seeds_and_mixed_tails` combines this family
with all seeds, one alternating first companion, two alternating
companions at every index at least two, and two ordinary companions
at every index strictly above $j$.

These fixed-index families supply the candidates used in the
simultaneous selection at all indices above.

## Every fixed positive alternating index

Write $\mathcal T_{r,j}$ for the generating series of the $j$-th
canonical alternating companion. For every $j\ge1$, there is a
strictly increasing sequence $e_j^-(i)$ with

$$
e_j^-(i)\ge i+2j+5,\qquad
j<\left\lfloor\frac{e_j^-(i)}2\right\rfloor,
$$

such that $\{\mathcal T_{e_j^-(i),j}:i\ge0\}$ is algebraically
independent over $K_{\rm seeds}$. This is an unconditional statement
about actual companions in their canonical recurrence ranges.

The entry point is
[`Coincident.AlternatingEveryIndex.alternating_over_all_seed_derivatives`](../BinomialPowerSums/CoincidentAlternatingEveryIndex.lean).
Its finite formulation `arbitrarily_many_at_every_positive_index`
allows every requested multiplicity $N$; `all_seeds_independent`
adjoins all ordinary and alternating seed values over $\mathbb C(z)$.

The proof uses weighted coefficient blocks beginning at $(p-1)/2$.
[`CoincidentSignedCoordinates`](../BinomialPowerSums/CoincidentSignedCoordinates.lean)
computes the prime operation on the actual normalized companions.
For index one the reference coordinate is parabolic; at every higher
index the corrected coordinates have constant velocities.
[`CoincidentSignedRecovery`](../BinomialPowerSums/CoincidentSignedRecovery.lean)
proves independence after the invertible normalization is undone.
The required independent velocities come from the following infinite-rank
argument.

### A direct joint theorem for two prescribed indices

[`Coincident.MixedEveryIndex.exists_joint_infinite`](../BinomialPowerSums/CoincidentMixedEveryIndex.lean)
also gives a direct simultaneous recovery of the ordinary and alternating
families at independently prescribed positive indices $j$ and $k$.
The companion series associated with the two selected increasing exponent
sequences are jointly algebraically independent over $K_{\rm seeds}$;
the finite statement allows arbitrary multiplicities
$N$ and $M$. `exists_joint_with_all_seeds` adjoins all seed values.

The key coefficient-field calculation is specific to the corrected
series: subtracting the odd reference correction cancels its first
half-prime residue. The resulting invariants are constants for the
ordinary prime operation. Conversely, every ordinary companion is
constant for the half-prime operation. These identities are proved in
[`CoincidentCrossConstants`](../BinomialPowerSums/CoincidentCrossConstants.lean).
[`SeedInvariantScalars`](../BinomialPowerSums/SeedInvariantScalars.lean)
justifies the two enlarged coefficient fields and the transfers of
algebraic independence. Thus the direct mixed recovery uses the
actual arithmetic of both families.

## Signed harmonic corrections and the joint criterion

The alternating argument uses the odd binomial row. Put

$$
\widetilde q_r(z)=\frac{1}{T_r(z)}
 \sum_{n\ge0}\sum_{k=0}^{2n+1}(-1)^{n+k}
 \binom{2n+1}{k}^{r}(H_k-H_{2n+1-k})z^n.
$$

This is the actual normalized odd harmonic correction;
`Coincident.OddHarmonicRank.halfReduced_eq` checks the identity with
the series used in the prime-block proof. In an odd row, precisely
the two middle binomial coefficients are maximal, and their harmonic
weights are both $-1/(n+1)$. The finite-sum limit and the strict
central-binomial product inequality therefore give

$$
\frac{[z^n]\widetilde q_r}{M_{2n+1}^{r}}
 \longrightarrow -\frac{2}{n+1}.
$$

[`CoincidentOddAsymptotics`](../BinomialPowerSums/CoincidentOddAsymptotics.lean)
checks the quotient induction, retaining the signs. Subtracting
$\widetilde q_4$ and applying the exponential-growth argument proves
infinite rank of the actual differences
$\widetilde q_r-\widetilde q_4$ for $r\ge5$.
[`CoincidentOddRank`](../BinomialPowerSums/CoincidentOddRank.lean)
selects an infinite rationally independent family without an
additional rank hypothesis.

The corresponding prime-digit law has its jumps at
$ap+(p-1)/2$, whereas the ordinary law has jumps at $ap$.
[`CoincidentOddDigitIndependence`](../BinomialPowerSums/CoincidentOddDigitIndependence.lean)
proves the signed-law independence criterion. More generally,
[`Coincident.MixedDigits.independent_of_linearIndependent`](../BinomialPowerSums/CoincidentMixedDigitIndependence.lean)
proves **joint** algebraic independence over $K_{\rm seeds}$ from
separate rational linear independence in the ordinary and odd law
spaces. No cross-family independence hypothesis is imposed. Its
proof eliminates coefficients in the interleaved order
$(p-1)/2,p,(3p-1)/2,2p,\ldots$.

## Boundary estimates for the prescribed-exponent problem

The remaining prescribed-exponent problem needs information beyond the
infinite-rank selection argument. The following arithmetic estimates
are now proved for the actual coefficients. Put

$$
D_r(n)=\sum_{a=0}^{n}\binom na^r(H_n-H_a).
$$

[`CoincidentHarmonicComparison`](../BinomialPowerSums/CoincidentHarmonicComparison.lean)
proves the weighted comparison

$$
D_r(n)F_1(n)\le D_1(n)F_r(n)\qquad(r\ge1).
$$

[`CoincidentBinomialHarmonic`](../BinomialPowerSums/CoincidentBinomialHarmonic.lean)
then proves the exact identity and its strict consequence

$$
\frac{D_1(n)}{2^n}=\sum_{a=1}^{n}\frac{1}{a2^a},
\qquad
\frac{D_r(n)}{F_r(n)}<\log 2\quad(r\ge1).
$$

[`CoincidentBoundaryBounds`](../BinomialPowerSums/CoincidentBoundaryBounds.lean)
proves

$$
\frac{1}{(n+1)^r}\le\frac{F_r(n)}{2^{rn}},
\qquad
\frac{F_r(n)}{2^{rn}}\le\frac{4}{(n+1)^2}\quad(r\ge5).
$$

Thus the seed series is summable at $z=2^{-r}$ for $r\ge5$, whereas
multiplying its boundary coefficients by $(n+1)^r$ gives a nonsummable
series. The proofs use elementary central-binomial estimates.

[`CoincidentBoundaryHarmonic`](../BinomialPowerSums/CoincidentBoundaryHarmonic.lean)
also proves convergence of the harmonic numerator at the same point and

$$
\frac{\sum_{n\ge0}D_r(n)2^{-rn}}
     {\sum_{n\ge0}F_r(n)2^{-rn}}<\log 2\qquad(r\ge5).
$$

The denominator is at least one. Strictness follows from the
coefficient-zero term after summable domination has been established.
These results do not yet prove independence for prescribed exponents: the
fixed-exponent harmonic limit and the analytic nonextension argument
still need to be formalized.

## The fifth-power module over the complex parameter field

The preceding continuation proved simplicity over $\mathbb Q(z)$.
This update proves it over $\mathbb C(z)$ and identifies the module with

$$
V_5=\operatorname{span}_{\mathbb C(z)}
 \{F_5,F_5',F_5'',\ldots\}\subset\mathbb C((z)).
$$

[`HigherConnectionExtension`](../BinomialPowerSums/HigherConnectionExtension.lean)
constructs scalar extension in basis coordinates, including the
extension and restriction of horizontal functionals.
[`FifthComplexField`](../BinomialPowerSums/FifthComplexField.lean)
checks the scalar towers and the compatibility of parameter derivations.

[`FifthComplexModule`](../BinomialPowerSums/FifthComplexModule.lean)
proves a full local solution system and simplicity after scalar
extension. The crucial injectivity is proved again over $\mathbb C(z)$
using the exact complex differential order of $F_5$; simplicity is not
assumed to survive an arbitrary field extension.

[`FifthComplexSpan`](../BinomialPowerSums/FifthComplexSpan.lean)
proves that evaluation on $F_5$ identifies the coordinate module with
all of $V_5$. Its dimension is four, it is closed under differentiation,
and any differentiation-stable $\mathbb C(z)$-subspace of $V_5$ is either
zero or $V_5$.

The principal declarations are `FifthComplex.seedEquiv`,
`derivativeSpan_rank`, `derivativeSpan_stable`, and
`derivativeSpan_simple`. These concern **linear differential modules**.
They do not prove that $F_5,F_5',F_5'',F_5'''$ are algebraically
independent. The common global differential Galois representation and
the higher relative transcendence lengths still require proof.

### The alternating concomitant

Write the actual fifth-power equation as
$y^{(4)}+a_3y'''+a_2y''+a_1y'+a_0y=0$.
The two rational functions

$$
h=\frac{z^3(32z-1)(z^2-11z-1)}{4z-7},\qquad
k=\frac{z(640z^4-5152z^3+12024z^2+385z-7)}{(4z-7)^2}
$$

satisfy $2h'=a_3h$, $h''+k=a_2h$, and $k'=a_1h$.
[`FifthSymplecticCoefficients`](../BinomialPowerSums/FifthSymplecticCoefficients.lean)
checks these exact identities against the certified operator.

On jet vectors of two functions $y,v$, the form is

$$
\begin{aligned}
\langle y,v\rangle={}&h(yv'''-y'''v-y'v''+y''v')\\
&+h'(yv''-y''v)+k(yv'-y'v).
\end{aligned}
$$

It is alternating and nondegenerate. Its derivative vanishes when
both arguments solve the equation, over every differential extension
of $\mathbb Q(z)$.
[`FifthSymplecticForm`](../BinomialPowerSums/FifthSymplecticForm.lean)
proves these assertions.

[`FifthSymplecticSolutions`](../BinomialPowerSums/FifthSymplecticSolutions.lean)
then applies the form to the four actual logarithmic solutions at the
origin. The pairings are complex constants and are preserved by every
differential automorphism of this formal origin field fixing $\mathbb C(z)$.
[`FifthSymplecticGram`](../BinomialPowerSums/FifthSymplecticGram.lean)
proves that their complex Gram matrix is alternating and nondegenerate:
its determinant factors through the certified nonzero Wronskian and
the determinant of the rational concomitant.

This supplies the invariant form on an actual full solution basis
required for a symplectic-group argument. It does not identify the
global group with $\operatorname{Sp}_4$. In particular, local solution
fields at different singularities have not yet been placed in one
common global Picard–Vessiot representation.

## The literal generic hypersurfaces

Let $d=r-1\ge1$, let
$R=\mathbb Q[u_1^{\pm1},\ldots,u_d^{\pm1}]$, and put

$$
P_+=\prod_{i=1}^d(1+u_i)
 \left(1+\frac1{\prod_i u_i}\right),\qquad
P_-=\prod_{i=1}^d(1+u_i)
 \left(1-\frac1{\prod_i u_i}\right).
$$

Over $K=\mathbb Q(z)$, the two coordinate rings are exactly

$$
(K\otimes_{\mathbb Q}R)/(1-zP_+),\qquad
(K\otimes_{\mathbb Q}R)/(1+zP_-^2).
$$

For a general element $S\in R$,
[`GenericHypersurface`](../BinomialPowerSums/GenericHypersurface.lean)
constructs the generic fibre of the map $z\mapsto S^{-1}$ on $R[S^{-1}]$.
[`GenericHypersurfacePresentation`](../BinomialPowerSums/GenericHypersurfacePresentation.lean)
identifies it with the literal quotient by $(1-zS)$, by its universal
property. No radical or component selection enters the definition.

Localization preserves regularity. A finite-type regular algebra over
a perfect field is smooth. These facts give the uniform
[generic-fibre smoothness theorem](../geometry/BoundaryStrata/GenericFiberSmooth.lean).
[`TorusHypersurface`](../BinomialPowerSums/TorusHypersurface.lean)
constructs algebraic-closure points for both actual symbols and proves
nonemptiness and integrality over $K$.

The final theorem
[`TorusHypersurface.both_smooth_integral`](../geometry/BoundaryStrata/TorusHypersurfaceSmooth.lean)
asserts smoothness, integrality and nonemptiness of both actual
hypersurfaces for every $r=n+2$. It does not assert geometric
integrality of the signed hypersurface, which splits after the relevant
quadratic extension of constants.

### Dimension and the actual first residue

Both hypersurfaces have relative dimension $r-2$ over $K$.
[`GenericHypersurfaceDimension`](../BinomialPowerSums/GenericHypersurfaceDimension.lean)
first proves this at the level of transcendence degree. Localization
preserves the transcendence degree over $\mathbb Q$, and passing to
the generic parameter field subtracts one.
[`TorusRelativeDimension`](../geometry/BoundaryStrata/TorusRelativeDimension.lean)
proves the geometric assertion `SmoothOfRelativeDimension (r-2)`
for the actual structure morphisms and the Krull dimension $r-2$
of the local ring at every closed point.

The defining equation is a non-zero-divisor in the ambient torus.
[`TorusPolarDivisor`](../geometry/BoundaryStrata/TorusPolarDivisor.lean)
constructs its invertible ideal sheaf and proves that the actual
smooth divisor has an adapted simple normal-crossing affine cover.
There is only one irreducible component over $K$. Every nonempty
residue stratum is therefore the original divisor, and there are
no strata involving two distinct components.

[`TorusPolarResidue`](../geometry/BoundaryStrata/TorusPolarResidue.lean)
identifies the first graded logarithmic cohomology in degree $q$ with
the degree-$q-1$ cohomology of this actual divisor. Its first residue
map is horizontal for the Katz–Oda connections. The theorem
`polar_simple_constituent` consequently places a simple constituent
of the logarithmic connection either in degree $q$ on the ambient
torus or in degree $q-1$ on the hypersurface. The constituent is an
explicit input to this theorem.

Thus the geometry of the shift $r-1\mapsto r-2$ is formalized on the
literal hypersurfaces. The actual seed has now been connected to this
logarithmic cohomology, as described below. The ambient term is excluded
below for every nonscalar simple seed constituent. A smooth projective
compactification carrying that constituent, and its exclusion from
every smaller smooth degree, remain additional formalization tasks.

### The two literal seed periods

The period input is now explicit for both seeds. Write
$U=\prod(1+u_i)$ and $W=\prod(1+u_i^{-1})$. The ordinary and alternating
integrands have numerator one and respective denominators

$$
1-z(U+W),\qquad 1+z(U-W)^2.
$$

[`TorusSeedPeriod`](../BinomialPowerSums/TorusSeedPeriod.lean) and
[`TorusSignedSeedPeriod`](../BinomialPowerSums/TorusSignedSeedPeriod.lean)
prove convergence and the exact binomial-power coefficients of these
single torus integrals. There are no auxiliary interval coordinates,
extra period summands or polynomial corrections. In the signed case
the proof directly integrates the geometric series of the signed
symbol in the original parameter.

The declarations `ordinary_laurent_quotient` and
`alternating_laurent_quotient` construct horizontal surjections from
the cyclic modules generated by these actual top-form classes onto
the canonical Laurent derivative modules of the two seeds. Every
rational differential-operator representative is preserved, including
operators with a pole at the origin.

The [ordinary coordinate comparison](../BinomialPowerSums/TorusSeedCoordinates.lean)
and [signed coordinate comparison](../BinomialPowerSums/TorusSignedSeedCoordinates.lean)
identify their coordinate rings with the respective literal polar
complements over $\mathbb Q(z)$. They take the defining equations to
the displayed denominators exactly, without replacing an equation
by its radical or selecting a component. These are algebra
isomorphisms over the original parameter field.

[`TorusBlockCohomology`](../BinomialPowerSums/TorusBlockCohomology.lean)
proves that every positive face column vanishes when there are no
interval coordinates. Consequently
[`TorusSeedCohomology`](../BinomialPowerSums/TorusSeedCohomology.lean)
places the actual seed connection in the Serre class generated by
the single intrinsic Gauss–Manin group in degree $r-1$ on its
polar complement.

[`TorusSeedResidue`](../geometry/BoundaryStrata/TorusSeedResidue.lean)
then constructs the actual open immersion into the original torus,
proves its exact range and compatibility with the structure map,
and applies the horizontal logarithmic comparison. Thus every simple
constituent of the actual seed occurs either in degree $r-1$ on the
ambient torus or in degree $r-2$ on the literal polar hypersurface.
This is the conclusion of `ordinary_seed_residue` and
`alternating_seed_residue`. The input is a simple constituent of the
seed itself; no geometric realization or residue tower is assumed.

### Excluding the ambient torus

[`TorusLaurentDensities`](../BinomialPowerSums/TorusLaurentDensities.lean)
works in the literal principal-open coordinate algebra. Every regular
function is a finite Laurent sum, and every ordinary-volume character
except $x_1^{-1}\cdots x_d^{-1}$ has an explicit primitive.
[`TorusTopRankOne`](../BinomialPowerSums/TorusTopRankOne.lean) consequently
constructs a horizontal surjection from the scalar connection onto the
top density quotient.

[`TorusBlockTopComparison`](../BinomialPowerSums/TorusBlockTopComparison.lean)
and [`AffineIsoConnection`](../BinomialPowerSums/AffineIsoConnection.lean)
transfer this calculation to intrinsic cohomology and then to the
original scalar-extended torus, preserving its Katz–Oda connection.
The result in
[`TorusAmbientCohomology`](../geometry/BoundaryStrata/TorusAmbientCohomology.lean)
is that every simple constituent in top degree is a subquotient of the
scalar connection.

Thus `ordinary_seed_hypersurface` and `alternating_seed_hypersurface`
place every nonscalar simple constituent of the actual seed in degree
$r-2$ on the literal smooth polar hypersurface. Here “nonscalar” means
that the constituent is not a subquotient of the scalar connection;
rank greater than one suffices. The theorem constructs the period,
coordinate and residue comparisons. Its remaining input is a nonscalar
simple constituent of the seed, rather than a geometric realization.

[`FifthTorusMiddle.fifth_seed_hypersurface`](../geometry/BoundaryStrata/FifthTorusMiddle.lean)
discharges both inputs for the actual ordinary fifth-power minimal
module. It uses the proved simplicity and rank four, together with the
horizontal minimal-operator equivalence, and gives

$$
M_{F_5}\quad\text{is a horizontal subquotient of}\quad
H^3_{\mathrm{dR}}(Y_5/\mathbb Q(z)),
$$

where $Y_5$ is the original ordinary polar hypersurface inside the
four-dimensional torus. This is an unconditional realization on that
smooth affine threefold. Its projective realization and sharp
minimality in degree three are not asserted here.

## Verification and remaining endpoints

The root library imports the new core modules. The theorem index checks
the public endpoints. The whole-project audit inspects every serialized
project declaration, including private and generated entries. The
continuation audit additionally replays every new type and available
body in Lean's kernel and checks the body against its declared type.
The new geometric modules receive the same kernel replay in the
companion audit. No new axiom, unsafe declaration, partial declaration,
or admitted proof is used.

The remaining unrestricted endpoints are:

1. Algebraic independence for every prescribed collection of admissible
   companions, including unrestricted coincident indices in both families.
2. The exact predicted relative derivative lengths for higher exponents,
   with the required global differential Galois comparison.
3. The general smooth projective realization and minimality in degree
   $r-2$, including the required general seed simplicity and local
   monodromy block, the transfer to a smooth projective compactification,
   and the obstruction in all smaller smooth degrees.
