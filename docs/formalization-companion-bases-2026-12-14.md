# Prescribed companion indices and the complete fifth-power basis

This continuation proves new instances of Theorems 1.5 and 12.1. The
remaining unrestricted assertions are listed in the scope table below.

The checked proof revision is
[`dc9b3d4ce635`](https://github.com/KhaiHoanMath/binomial-power-sums/tree/dc9b3d4ce635f9978635d23f067d563b1560386f).
All 37 added proof modules passed the strict Lean build, manuscript
entry-point checks, declaration axiom audit, and serialized-proof kernel
recheck. The [complete verification](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49249374123),
[four component builds](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49249374221),
and [geometry verification](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49249374251)
all passed.

Write $K=\mathbb C(z)$. Let $E_{\mathrm{seed}}$ be the subfield of
$\mathbb C((z))$ generated over $K$ by every derivative of every ordinary
and alternating seed with exponent at least three. Write
$A_{r,j}(z)$ and $B_{r,j}(z)$ for the canonical ordinary and normalized
alternating companion generating series, respectively. Companion index
zero is the corresponding seed.

## Ordinary companions with individual indices

For any index type $I$, any injective map $r:I\to\mathbb N$ with
$r(i)\ge5$, and any independently chosen positive indices $j(i)$, the
family

$$
  \bigl(A_{r(i),j(i)}\bigr)_{i\in I}
$$

is algebraically independent over $E_{\mathrm{seed}}$. The result applies
to finite and infinite families. The theorem on the deformation rows
allows all positive indices; for canonical recurrence companions, restrict
to $j(i)<\lfloor(r(i)+1)/2\rfloor$. There is one selected positive row
per distinct exponent in this new assertion.

The main entry points are
`Coincident.OrdinaryVariable.variable_positive_indices` and
`variable_positive_indices_and_all_seeds` in
[OrdinaryVariableAllIndices.lean](../BinomialPowerSums/OrdinaryVariableAllIndices.lean).
The second statement adjoins all ordinary and alternating seed values to
the independent family over $K$.

The proof retains the harmonic reference while processing the prescribed
indices in increasing prime weight. At index one, a quadratic correction
turns the first flow into an affine flow whose reference velocity is one.
At a higher index, the corresponding odd flow recovers the new rows while
fixing the previously recovered rows and the unused harmonic velocities.
An even flow recovers the auxiliary cubic reference. A polynomial change
of coordinates then returns the original companion series. Finite
character passes from finite index sets to arbitrary index types.

The reusable affine lemma is
[AffineFlowPolynomial.lean](../BinomialPowerSums/AffineFlowPolynomial.lean):
a nonzero distinguished velocity in the coefficient ring and independent
remaining velocities prevent a nonzero highest homogeneous part from
vanishing after the affine substitution. The arithmetic version is
[PartialPrimeAffine.lean](../BinomialPowerSums/PartialPrimeAffine.lean).

## Six prescribed alternating exponents

Let $0\le n\le6$, let $r_1,\ldots,r_n$ be distinct exponents, and choose

$$
  1\le j_i<\lfloor r_i/2\rfloor
$$

independently. Then $B_{r_i,j_i}$, for $1\le i\le n$, are jointly
algebraically independent over $E_{\mathrm{seed}}$. There is no asymptotic
cutoff or condition on the gaps between the exponents. As before, one
companion is prescribed at each distinct exponent.

The exact endpoint is
`Coincident.SignedPrescribed.actual_prescribed_at_most_six_variable_indices`
in [SignedPrescribedSexticAllIndices.lean](../BinomialPowerSums/SignedPrescribedSexticAllIndices.lean).
Its `with_seeds` variant gives the joint family with all seed values over
$K$. The generic recovery theorem also upgrades the existing uniform
result: for every finite $n$, there is one exponent cutoff working for
every distinct family of size $n$ and every admissible individual index
assignment. See `uniform_actual_variable_indices` in
[SignedPrescribedAllIndices.lean](../BinomialPowerSums/SignedPrescribedAllIndices.lean).

The exact six-exponent argument extends the previous coefficient system
by its fifth nonconstant harmonic coordinate. The consecutive determinant
has 1,653 distinct exponential terms. Its leading base is $61\,122\,600$.
Exact integer positivity at table argument three and a domination inequality
from argument four prove positivity for the complete range. The discrete
Chebyshev theorem then handles arbitrary gaps, and an ordering argument
handles arbitrary injective exponent maps.

[SignedPrescribedSexticCertificate.lean](../BinomialPowerSums/SignedPrescribedSexticCertificate.lean)
checks the complete symbolic identity in Lean. The determinant is
organized into a directed collection of named smaller-minor identities;
the certificate is checked by kernel reduction. The supplemental
[Python verifier](../verification/check_signed_sextic_certificate.py)
independently reconstructs the coefficients by column multilinearity and
Vandermonde determinants, and checks the fifth coordinate against the
original binomial and harmonic recurrence. This Python calculation is
not a premise of any Lean theorem.

The six prescribed exponents also admit a prescribed finite tail above
one uniform cutoff. In
[SignedPrescribedVariableExtension.lean](../BinomialPowerSums/SignedPrescribedVariableExtension.lean),
the cutoff is independent of the positive index assignment in both the
fixed sextuple and the tail. The initial six exponents need not be above
the cutoff. A separate mixed endpoint retains every ordinary exponent at
a fixed base index and a prescribed pair at every higher ordinary index;
that mixed endpoint uses a common signed index.

## The full ordinary fifth-power companion field

Let $G_j=A_{5,j}$, for $j=0,1,2$. The new endpoint is

$$
  \operatorname{trdeg}_{K}
     K\bigl(G_j^{(k)}:0\le j\le2,\ k\ge0\bigr)=12.
$$

More precisely, the twelve elements

$$
  \bigl(G_j^{(k)}:0\le j\le2,\ 0\le k\le3\bigr)
$$

are algebraically independent and rationally generate that entire field.
There is an explicit $K$-algebra equivalence with the fraction field of
the polynomial ring in these twelve coordinates. Each companion adds
exactly four to the relative transcendence degree in every injective
ordering of the three companions.

The generator count uses the common monic order-four operator
$M=\partial^4+\sum_{k<4}a_k(z)\partial^k$, for which every $MG_j$ is
rational. Thus $G_j^{(4)}=MG_j-\sum_{k<4}a_k(z)G_j^{(k)}$, and repeated
differentiation keeps all higher jets in the field of the initial four.
The two positive companions have homogeneous differential order five,
but their rational-output equation already supplies this four-generator
upper bound. The new independence argument proves that the total upper
bound of twelve is attained.

All public endpoints are in
[FifthCompanionTranscendenceBasis.lean](../BinomialPowerSums/FifthCompanionTranscendenceBasis.lean):

| Assertion | Lean declaration in `FifthCompanionJets` |
| --- | --- |
| The actual twelve Laurent-series jets are independent | `twelve_laurent_jets_independent` |
| They form a transcendence basis of the full companion field | `candidateTuple_transcendenceBasis` |
| The exact transcendence degree is twelve | `trdeg_twelve` |
| The companion field is rational in the twelve jets | `fieldRationalEquiv` |
| Every companion contributes four, in any injective order | `relativeDepth_eq_four` |
| The manuscript's successive-degree formulation | `prescribed_increments` |
| The manuscript's prescribed initial-tuple formulation | `prescribed_transcendenceBasis` |

### Arbitrary rational bases and representatives

The result transfers to every rational basis of the solution-germ space
of every least-order recurrence for the ordinary fifth-power seed.
For any rational sequence representatives $u_0,u_1,u_2$ of that basis,
write $U_i(z)=\sum_{n\ge0}u_i(n)z^n$. The twelve initial derivatives $U_i^{(k)}$, $0\le i\le2$, $0\le k\le3$, are
independent and rationally generate their complete derivative field.
Finite changes to the chosen representatives are allowed.

[CompanionJetBasisChange.lean](../BinomialPowerSums/CompanionJetBasisChange.lean)
packages the existing bounded-jet spanning lemma in
[HalfLengths.lean](../BinomialPowerSums/HalfLengths.lean) into a transfer
theorem for finite rectangular independent families. A finite change of
representative contributes a polynomial, whose derivatives stay in the
rational base field. Spanning in the reverse direction then transfers
independence to any same-sized rational basis.

The concrete endpoints in
[FifthCompanionRepresentativeJets.lean](../BinomialPowerSums/FifthCompanionRepresentativeJets.lean)
are `FifthCompanionRepresentatives.minimal_recurrence_basis`,
`minimal_recurrence_generates`, and `minimal_recurrence_trdeg`. The file
also constructs `rationalEquiv` for the chosen representatives. The
recurrence hypotheses specify a nonzero coefficient at the highest
shift and actual annihilation of the fifth-power seed; the equality of
its rational solution space with the canonical one is proved in the
existing library.

The fields in these statements are generated by the actual companion
or representative series and their derivatives. The homogeneous
Picard–Vessiot field is a distinct intermediate field used in the proof.

### Proof structure

1. Construct the actual augmented differential field by adjoining the
   eight initial jets of the two positive companions to the homogeneous
   fifth-power solution field. A block fundamental matrix realizes this
   as an actual differential solution field with the same constants.
2. Lift homogeneous differential automorphisms to the augmented field,
   and apply the relative fixed-field theorem. The existing proof of the
   full homogeneous symplectic image supplies all the required actions.
3. Form the vector space of translations preserving every polynomial
   relation of the eight companion jets. Expressing translations in the
   fundamental solution basis makes this space invariant under the
   symplectic action.
4. Show that no nonzero constant combination of the two companion
   columns can lie in the homogeneous field. The nonsplitting argument
   combines the central symplectic element, the actual origin-fixed
   solution, and the proved independence of the three companion values.
5. The invariant translation block is therefore the whole
   eight-dimensional space. Translation invariance of a polynomial
   relation forces that relation to be zero. Thus the eight positive
   companion jets are independent over the homogeneous field.
6. Combine them with the independent four-jet seed block over $K$,
   descend to the original Laurent-series field, and use the proved
   differential equations to generate all higher derivatives rationally.
   The general relative-depth bounds then give the exact four-degree
   increments in every order.

The intermediate eight-jet lower bound and twelve-jet upper bound remain
available in [FifthCompanionJetBounds.lean](../BinomialPowerSums/FifthCompanionJetBounds.lean).
The final theorem identifies the upper bound exactly.

[FifthCompanionRelativeBasis.lean](../BinomialPowerSums/FifthCompanionRelativeBasis.lean)
also records the exact intermediate extension: the augmented solution
field is rational of relative transcendence degree eight over the entire
homogeneous fifth-power Picard–Vessiot field. Its eight rational
coordinates are the initial jets of the two positive companions.

## Precise remaining scope

| Main result | What remains beyond this continuation |
| --- | --- |
| Theorem 1.5 | Arbitrary prescribed simultaneous collections across both signs, every exponent, and every intermediate companion at each exponent. In particular, the exact signed theorem has size at most six; the uniform theorem for larger sizes retains its cutoff. The new individual-index results select one positive companion per distinct exponent. |
| Theorem 12.1 | The complete prescribed derivative bases and exact relative increments for arbitrary collections of exponents. The new twelve-coordinate result covers the full ordinary fifth-power singleton; joint independence with every other complete higher-exponent field is a further assertion. |
| Proposition 11.3 | The general simplicity and local-monodromy comparison needed to force sharp middle degree. The current projective bounds remain $1\le m\le2$ for the ordinary quartic and $1\le m\le3$ for the ordinary fifth power. |

The [monodromy audit](middle-degree-monodromy-audit-2026-12-14.md) checks
the relevant Katz theorem against its primary source and explains the
precise formal comparison still needed. No additional geometric axiom
is introduced.

## Verification

At the checked revision, the declaration audit traversed **28,163
serialized entries in 1,226 project modules**. The continuation audit
rechecked **6,399 declaration types and 6,381 bodies in 261 continuation
modules**. These cumulative totals include earlier continuations as well
as the 37 modules added here.

Every new proof module is included in the root import and continuation
audit. The strict build treats warnings as errors. The manuscript index
checks the public declarations above. The axiom audit permits only
`propext`, `Classical.choice`, and `Quot.sound`; the continuation audit
also replays serialized declaration types and bodies through Lean's
kernel. A separate component workflow builds the ordinary, signed, and
fifth-power endpoints independently to expose failures in each part.
