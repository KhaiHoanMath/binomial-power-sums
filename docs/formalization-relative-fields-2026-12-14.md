# Relative fifth-power bases and individually prescribed signed indices

This continuation extends the formalization of Theorems 1.5 and 12.1.
It also proves the algebraic passage from a nilpotent formal residue to
an exact logarithm-variation bound, an ingredient in Proposition 11.3.
The three unrestricted manuscript statements remain broader than the
results recorded here.

## 1. Four fifth-power derivatives over the complete lower field

Write $K=\mathbb C(z)$ and $f_5(z)=\sum_{n\ge0}F_5(n)z^n$. Let $E_0$
be the field generated over $K$ by every derivative of these five actual
companion series:

| Family | Companion indices | Lengths of the initial jet bases |
| --- | --- | --- |
| Ordinary cubic | $0,1$ | $2,2$ |
| Alternating cubic | $0$ | $2$ |
| Ordinary quartic | $0,1$ | $2,3$ |

Thus $E_0$ is `CompanionJets.jetField QuarticJet.triple`. The earlier
`QuarticJet.Triple.eleven_jet_basis` proves that these eleven jets form
a transcendence basis, generate $E_0$ as a field, and give
$\operatorname{trdeg}_K E_0=11$.

The new actual relative theorem is
[`FifthRelativeGalois.four_seed_jets_over_lower`](../BinomialPowerSums/FifthRelativeGalois.lean):

$$
f_5,\ f_5',\ f_5'',\ f_5'''
\quad\text{are algebraically independent over }E_0.
$$

The coefficient field includes all higher derivatives of all five
listed companions, including the inhomogeneous companions.
Put $E=E_0\langle f_5\rangle$. For every $k\ge0$ the relative
independence and shifted-generation theorems give

$$
E=E_0(f_5^{(k)},f_5^{(k+1)},f_5^{(k+2)},f_5^{(k+3)}),
\qquad \operatorname{trdeg}_{E_0}E=4,
\qquad \operatorname{trdeg}_K E=15.
$$

Every displayed quartet is a relative transcendence basis. The lower
eleven jets together with any shifted quartet are a transcendence basis
of the complete joint derivative field over $K$, and they generate that
field rationally.

The endpoints in
[`FifthRelativeDerivativeBasis`](../BinomialPowerSums/FifthRelativeDerivativeBasis.lean)
are `relative_trdeg`, `quartet_generates`, `quartet_basis`,
`shifted_independent`, `fifteen_jet_basis`, `fifteen_jets_generate`, and `joint_trdeg` in
`FifthComplex.RelativeToLower`.

### The actual relative-field argument

The proof uses generated fundamental fields inside the formal origin
logarithm field.

1. **Construct the lower equations and solutions.** The ordinary cubic
   and quartic inhomogeneous equations are augmented by constant
   coordinates. Together with the alternating cubic they give blocks
   of dimensions $3,2,4$. Their equations are checked for the actual
   series. The extra constants are recurrence discrepancies divided
   by $12$ and $20$, so no initial-value normalization is assumed.
2. **Construct a fundamental matrix at the origin.** For a power-series
   matrix $A(z)$ with nilpotent residue $A(0)$, a coefficient recurrence
   constructs $H(0)=I$ with $zH'=AH-HA(0)$. The maps
   $nI-\operatorname{ad}(A(0))$ are invertible by nilpotence. The
   fundamental matrix is $H\exp(\log(z)A(0))$.
   [`LowerOriginFundamental.lower_jetField_mem`](../BinomialPowerSums/LowerOriginFundamental.lean)
   places every derivative of the five companions in its solution field.
3. **Compare at the fifth conifold.** The lower equations are ordinary
   at $z=1/32$. Their normalized ordinary fundamental matrix is
   constructed there. Comparison is performed over the already
   identified fifth solution field. A constant transition matrix then
   makes every lower coordinate fixed by conifold logarithm translation.
4. **Obtain the whole relative symplectic image.** Every fifth-field
   differential automorphism extends to the joint fundamental field.
   The subgroup admitting lifts that fix the complete lower solution
   field is normal and contains the full nonzero conifold transvection
   flow. The previously proved absolute symplectic image and elementary
   normal-transvection generation give every symplectic isometry.
5. **Deduce independence and transport it to Laurent series.** A
   polynomial relation over the lower solution field is preserved by
   its fixing automorphisms. The full nonzero constant-vector orbit
   forces the relation to vanish identically. An injective map of the
   actual lower Laurent field into the lower solution factor gives
   the stated relative independence.

[`FifthRelativeFullImage.full_symplectic_lifts`](../BinomialPowerSums/FifthRelativeFullImage.lean)
records the full image with actual differential joint-field lift
witnesses. Its `lift_fifth_fixing_lower` extends each prescribed actual
fifth-field automorphism while fixing the entire lower factor, and
`fifth_lower_intersection` shows that the two factors intersect in $K$.
The stronger
[`lowerField_linearlyDisjoint`](../BinomialPowerSums/FifthRelativeFieldDisjoint.lean)
proves that the complete solution fields are linearly disjoint over $K$.
It descends a minimal linear relation to coefficients in the certified
common fixed field. Neither field is assumed algebraic over $K$.
The construction does not assume an embedding of the entire
Laurent field into that joint field: only the required coefficient
field is mapped, with its ambient compatibility proved.

### Reusable differential-field results

[`DifferentialGaloisExtension`](../BinomialPowerSums/DifferentialGaloisExtension.lean)
extends a differential automorphism of an intermediate field to a
generated fundamental field with the stated constant-field hypotheses.
The intermediate field need not itself be assumed Picard–Vessiot.
[`DifferentialMatrixField`](../BinomialPowerSums/DifferentialMatrixField.lean)
constructs the coordinate field, its derivation and fundamental matrix,
and its fraction-ring structure.
[`DifferentialFieldNormality`](../BinomialPowerSums/DifferentialFieldNormality.lean)
proves existence of differential embeddings into full-solution ambient
fields, equality of the ranges of two such embeddings, and the induced
differential automorphism.
[`DifferentialMatrixFieldActions`](../BinomialPowerSums/DifferentialMatrixFieldActions.lean)
proves preservation of solution factors under ambient automorphisms.

For classical background see Michael F. Singer,
*Introduction to the Galois Theory of Linear Differential Equations*,
[arXiv:0712.4124](https://arxiv.org/abs/0712.4124). The repository proves
the needed results; this reference is not a formal assumption.

## 2. Independently chosen alternating companion indices

Let $B$ be `PrimeJet.field PrimeJet.seeds`, generated by all derivatives
of all ordinary and alternating seeds. Write $b_{r,j}$ for an actual
alternating companion generating series.

For any five exponents $4\le r_0<\cdots<r_4$, and independently chosen
indices $0<j_i<\lfloor r_i/2\rfloor$, the five series $b_{r_i,j_i}$
are algebraically independent over $B$. This is
[`actual_quintuple_variable_indices`](../BinomialPowerSums/SignedPrescribedAllIndices.lean).
It includes mixtures of first and higher indices. The entry-point file
checks exponents $(4,7,12,19,104)$ with indices $(1,2,4,7,40)$.

For every finite cardinality $n$, `uniform_actual_variable_indices`
gives a single cutoff $N$ such that every injective exponent tuple
$r_i\ge N$ and every admissible positive index assignment $j_i$ gives
an independent family over $B$. The cutoff is chosen **before** the
exponents and all their indices. There is no restriction on exponent
gaps. The cutoff is existential; no numerical value is asserted.

### Arbitrary fixed finite coefficient sets

The uniform assertion persists over $B(S)$ for any fixed finite set
$S\subset\mathbb C((z))$, without an independence assumption on $S$.
For each $n$, one cutoff works for every prescribed distinct exponent
tuple and every admissible positive index assignment.

A finite family already known to be independent over $B$ can also be
retained jointly with every sufficiently large prescribed signed tuple.
The retained family can contain both signs, different indices, or other
Laurent series. Its explicit independence hypothesis is necessary; the
theorem does not certify an arbitrary retained family automatically.

The endpoints in
[`SignedPrescribedVariableExtension`](../BinomialPowerSums/SignedPrescribedVariableExtension.lean)
are `uniform_variable_over_finite_field`,
`uniform_variable_joint_finite_family`, and
`actual_quintuple_variable_with_uniform_tail`. The last retains five
arbitrary exponents with individually chosen indices, and adds any
prescribed finite sufficiently large tail with individually chosen indices.

### Proof mechanisms

At the lowest signed prime weight, every reduced harmonic velocity
$q_i$ has derivative $2$. Relative to one unused velocity $a$, the
differences $q_i-a$ are invariant, while $a^2/4$ has derivative $a$ and
second derivative $2$. A parabolic argument recovers first-index
coordinates while retaining unused velocities. When all requested indices
are one, an actual first coordinate supplies the reference. Higher indices are then
replaced in increasing odd weight; every later operation fixes the
previously recovered coordinates. These steps are in `GradedPrimeFlow`,
`SignedPrescribedFirstStage`, and `SignedPrescribedAllIndices`.

The finite-extension argument uses rank. If adjoining a fixed set of
rank $d$ destroyed uniform independence, one could choose $d+1$ bad
blocks at successively separated exponent heights. Their union is
independent by the original uniform theorem, but contraction by a
rank-$d$ set would lose at least $d+1$ ranks. A basis of an arbitrary
finite coefficient set and algebraic scalar extension give the version
without an independence assumption. The graded argument retains
injectivity of exponent heights while the indices vary.

## 3. Nilpotent residues and formal monodromy bounds

The new regular-singular infrastructure proves an exact algebraic bound.
For a power-series matrix $A(z)$ with nilpotent constant coefficient
$N=A(0)$, the constructed fundamental matrix is
$Y=H(z)\exp(tN)$, where $zH'=AH-HN$ and $zt'=1$.
If $N^q=0$ and logarithm translation sends $t$ to $t+c$ while fixing
the power-series coefficients and $c$, then

$$
(\sigma-1)^qY=0.
$$

[`NilpotentExponentialBounds`](../BinomialPowerSums/NilpotentExponentialBounds.lean)
proves $(\exp N-1)^q=0$ from $N^q=0$.
[`NilpotentResidueMonodromy`](../BinomialPowerSums/NilpotentResidueMonodromy.lean)
proves the iterated matrix-variation formula.
[`RegularSingularMonodromy`](../BinomialPowerSums/RegularSingularMonodromy.lean)
applies it to the constructed fundamental matrix, its entries, and
vectors with fixed coordinates.
[`RegularSingularSolutionMonodromy`](../BinomialPowerSums/RegularSingularSolutionMonodromy.lean)
extends the bound to every horizontal solution vector under the stated
no-new-constants hypothesis. The proof writes a solution as $Yb$, proves
$b'=0$, and uses the constant-field hypothesis to show that translation
fixes $b$.

These are formal differential-algebra theorems. To exclude lower smooth
cohomological degrees, one still needs the geometric logarithmic model
and its nilpotent-residue bound for the actual Gauss–Manin connection of
an arbitrary smooth variety. That geometric input is not established by
the new algebraic bounds. The classical reference is N. M. Katz,
*Nilpotent connections and the monodromy theorem: Applications of a result
of Turrittin*, Publications Mathématiques de l'IHÉS **39** (1970),
175–232, especially Theorem 14.3
([authoritative scan](https://www.numdam.org/item/PMIHES_1970__39__175_0.pdf)).
The reference is explanatory, not a Lean axiom.

## 4. Remaining obligations

| Main result | Precise remaining scope |
| --- | --- |
| Theorem 1.5 | Arbitrary prescribed simultaneous collections across both signs, all exponents, and every intermediate index. The new variable-index theorems choose one positive alternating companion per distinct exponent. Several intermediate companions at the same exponent, and arbitrary prescribed small-exponent signed families of size greater than five, remain outside these exact endpoints. |
| Theorem 12.1 | Complete higher derivative bases and the predicted successive relative transcendence degrees for all companions and all exponents. The new relative computation adjoins the ordinary fifth-power **seed** to the complete lower field. It does not include its positive companions at indices one and two, nor the full higher enumeration. |
| Proposition 11.3 | General seed simplicity and exclusion of every lower smooth cohomological degree. The projective bounds remain $1\le m\le3$ for $F_5$ and $1\le m\le2$ for $F_4$; the new residue lemmas do not yet exclude degrees one and two for $F_5$, or degree one for $F_4$. |

The full fifth-power symplectic image, unconditional absolute four-jet
independence, origin–conifold comparison, and absolute projectivity were
already proved in the preceding continuations. They are used here and
are not counted again as newly completed obligations.

## 5. Verification

All new modules are included in the root library and the declaration-level
continuation audit. The manuscript entry-point file records the actual
relative independence and degree statements, the variable-index signed
endpoints, and the formal residue bounds. The standard build, manuscript
entry-point checks, axiom audit, and serialized-declaration kernel replay
remain the publication gates. No geometric hypothesis is replaced by an
axiom or omitted from a theorem statement.
