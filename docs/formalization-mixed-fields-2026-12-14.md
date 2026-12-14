# Mixed companions, complete derivative fields, and projective filtrations

This continuation extends the formalized portions of Theorem 1.5, Theorem
12.1, and Proposition 11.3. The unrestricted statements remain separate
from the families covered here.

Write $K=\mathbb C(z)$ and let $E_{\mathrm{seed}}$ be the repository's field
of all derivatives of the ordinary and normalized alternating seeds indexed
by `Label`. Write $A_{r,j}$ and $B_{r,j}$ for the generating series of
`ordinaryCompanion r j` and `alternatingCompanion r j`.

## Mixed families with individual indices

Choose any finite or infinite family $A_{r_i,j_i}$ with distinct $r_i\ge5$
and independently chosen $j_i>0$. Choose at most six signed companions
$B_{s_a,k_a}$ with distinct $s_a$ and $0<k_a<\lfloor s_a/2\rfloor$.
Their union is algebraically independent over $E_{\mathrm{seed}}$.
Ordinary and signed exponent sets may overlap.

For each finite signed cardinality $n$, there is also a cutoff $N(n)$
giving the same conclusion when every signed exponent is at least $N(n)$.
It is uniform over the entire ordinary family and both index assignments.
The ordinary exponents still need only satisfy $r_i\ge5$.

The proof retains signed harmonic invariants during ordinary recovery,
then recovers signed first coordinates by the parabolic action and higher
coordinates in increasing prime weight. The degree-six certificate gives
the exact small-cardinality statement. Uniform harmonic-difference
independence gives arbitrary fixed signed cardinalities.

- [`MixedVariableCompanions`](../BinomialPowerSums/MixedVariableCompanions.lean): `at_most_six` and its joint-seed version.
- [`MixedVariableUniform`](../BinomialPowerSums/MixedVariableUniform.lean): one signed cutoff uniform over all ordinary families.
- [`MixedVariableRepresentatives`](../BinomialPowerSums/MixedVariableRepresentatives.lean): arbitrary finite-prefix changes.
- [`MixedVariableTails`](../BinomialPowerSums/MixedVariableTails.lean): two distinct, admissible signed rows at every index above a positive cutoff bounding the indices of a signed base of at most six distinct exponents, with ordinary indices in their recurrence-basis ranges.

The unrestricted ordinary family still selects one companion per exponent.
The tail may reuse exponents at different admissible indices.

## Uniform independence after finite adjunction

Let $K\subseteq L$ be fields, $f(r,j)\in L$, and $P(r,j)$ an admissibility
condition. Suppose that for every $n$, all tuples of $n$ distinct sufficiently
large parameters are algebraically independent over $K$, uniformly in
admissible indices. Then for every fixed finite $S\subset L$, the same
assertion holds over $K(S)$. The new cutoff depends on $S$ and $n$ but is
still uniform in the selected parameters and auxiliary indices.

No independence hypothesis on $S$ is needed. A fixed finite independent
family can therefore be retained while adjoining any tuple of a prescribed
finite size above one common cutoff.

The proof uses the algebraic matroid. If two disjoint blocks have independent
union, contracting one element cannot make both blocks dependent: that
element would lie in both closures, hence in the closure of the empty
intersection, contradicting its being a nonloop. Loops and elements outside
the ground set are handled separately. Two sufficiently separated bad
tuples contradict this observation. Induction handles finite contraction;
a basis of the contracted set identifies it with field adjunction.

A companion rank argument also proves that only finitely many parameters
have any admissible value algebraic over $K(S)$. This exceptional set is
uniform in the auxiliary index. The proofs are existential and do not
compute a numerical cutoff from the adjoined elements.

See [`MatroidUniformIndependence`](../BinomialPowerSums/MatroidUniformIndependence.lean),
[`AlgebraicUniformExtension`](../BinomialPowerSums/AlgebraicUniformExtension.lean),
and [`AlgebraicUniformFamilies`](../BinomialPowerSums/AlgebraicUniformFamilies.lean).

## Complete fixed derivative fields as coefficient fields

The finite-adjunction theorem applies to ordinary and signed companions
over $E_{\mathrm{seed}}$, uniformly in their individual positive indices
(with $j<\lfloor r/2\rfloor$ in the signed case).

For a finite set $t$ of recurrence labels, let $J_t$ be the field generated
over $K$ by every derivative of every canonical companion belonging to $t$.
The existing differential equations express $J_t$ using finitely many
initial jets, without assuming that these jets are independent. It follows
that for every fixed $t$ and tuple size $n$, all sufficiently large distinct
exponents give ordinary or signed companion tuples independent over
$E_{\mathrm{seed}}J_t$.

[`CompanionUniformFiniteExtension`](../BinomialPowerSums/CompanionUniformFiniteExtension.lean)
contains the finite-set and joint-family statements.
[`CompanionUniformDerivativeBase`](../BinomialPowerSums/CompanionUniformDerivativeBase.lean)
proves `initialJetSet_generates`, `initialJetSet_generates_extension`,
`ordinary_over_derivative_extension`, and
`alternating_over_derivative_extension`.

These are relative-independence theorems for the new companion values;
they do not identify all higher derivative contributions of those values.

## Fifth-power fields of arbitrary rational solution families

Let $U_1,\ldots,U_m:\mathbb N\to\mathbb Q$ be rational-valued sequences
representing solution germs of the ordinary fifth-power recurrence, and put

$$
d=\dim_{\mathbb Q}\operatorname{span}\{[U_1],\ldots,[U_m]\}.
$$

Then $0\le d\le3$, and the field generated over $K$ by every derivative of
their generating series is purely transcendental of transcendence degree
$4d$. Dependent families, the zero-dimensional case, incomplete independent
families, and arbitrary finite-prefix changes are included.

For an independent family, choose a separate starting derivative order
$a_i\ge0$ for each member. The $4m$ derivatives

$$
G_i^{(a_i)},\ G_i^{(a_i+1)},\ G_i^{(a_i+2)},\ G_i^{(a_i+3)}
\qquad(1\le i\le m),\qquad G_i(z)=\sum_nU_i(n)z^n,
$$

are independent and rationally generate the entire derivative field.
A complete rational basis gives twelve coordinates with three independent
starting orders.

The proof evaluates the actual simple rank-four fifth-power connection
on each representative, retaining the rational correction from its
inhomogeneous equation. Any four consecutive connection iterates of the
cyclic seed vector span the rank-four module, so they recover every derivative.
An independent family is extended to a rational basis. A dependent family is replaced by a basis
of its rational germ span. Equality of germ spans gives equality of the
complete derivative fields, including finite-prefix polynomial corrections.

- [`FifthCompanionShiftedJets`](../BinomialPowerSums/FifthCompanionShiftedJets.lean): shifted quartets and complete rational bases.
- [`FifthPartialRepresentativeJets`](../BinomialPowerSums/FifthPartialRepresentativeJets.lean): independent families and degree $4m$.
- [`FifthCompanionSpanFields`](../BinomialPowerSums/FifthCompanionSpanFields.lean): arbitrary families and degree $4d$.

The twelve shifted canonical jets can also coexist with two ordinary
companions at every index at least three, one signed companion at index
one, and two signed companions at every index at least two, with the
specified admissibility and within-pair distinctness conditions.
[`FifthCompanionMixedFamilies`](../BinomialPowerSums/FifthCompanionMixedFamilies.lean)
gives both joint independence and independence of the entire external
companion tower over the complete fifth-power derivative field.
The external entries are companion values, not full higher derivative blocks.

## Projective filtrations without seed simplicity

For every $r\ge2$, the entire ordinary or normalized alternating seed
connection has a finite filtration whose successive quotients are horizontal subquotients of

$$
H^m_{\mathrm{dR}}(X/\mathbb Q(z)),\qquad
X\text{ smooth projective of relative dimension }m\le r-2.
$$

The conclusion also holds for every finite-dimensional horizontal
subquotient and for the seed's actual least scalar differential module.
The projective realizations include closed immersions into finite-dimensional
projective space over the original parameter field.

The algebraic argument is induction on dimension. A nonsimple connection
has a proper nonzero stable submodule; both it and its quotient have smaller
dimension. All simple constituents remain actual subquotients of the original
connection. The existing projective middle-dimension bound applies to
these constituents; subquotients of the scalar connection have degree zero.

See [`FiniteConnectionFiltration`](../BinomialPowerSums/FiniteConnectionFiltration.lean),
[`ProjectiveConnectionFiltration`](../BinomialPowerSums/ProjectiveConnectionFiltration.lean),
and the actual-seed specialization
[`SeedProjectiveFiltration`](../geometry/BoundaryStrata/SeedProjectiveFiltration.lean).
This finite-extension result does not assert realization of the entire
connection in one cohomology group or force every nontrivial piece to
have sharp degree $r-2$.

## Remaining main-result boundaries

| Main result | Remaining general assertion |
| --- | --- |
| Theorem 1.4 | The general sharp differential orders, seed simplicity, full symplectic/orthogonal Galois images, and canonical homogeneous-solution criterion. The ordinary fifth-power seed case is checked; the all-exponent `SeedSolutionSpan` input remains. Exact grades, geometric origin, and arithmetic order bounds are already formalized. |
| Theorem 1.5 | Arbitrary prescribed simultaneous collections containing all intermediate companions across both signs and all exponents. The mixed theorem has one ordinary companion per exponent; exact signed families have size at most six, while arbitrary fixed signed sizes use a cutoff. |
| Theorem 12.1 | Complete derivative bases and exact successive relative transcendence degrees for arbitrary higher-exponent collections. The fifth-power calculation and relative-independence extensions do not supply these general derivative lengths. |
| Proposition 11.3 | Sharp realization in degree $r-2$ in general, including the geometric local-monodromy comparison and exclusion of lower degrees. The finite projective filtration removes simplicity from the bounded statement. |

## Verification

The toolchain remains Lean 4.33.1 with pinned dependency revisions. New
modules are included in the root import inventory, manuscript entry-point
checks, and serialized-declaration continuation audit. The audit checks
declaration types and available bodies in the kernel, rejects unsafe and
partial declarations in the continuation, and permits only `propext`,
`Classical.choice`, and `Quot.sound`. The geometric specialization has a
separate build and kernel/axiom audit against the pinned resolution library.

The proof revision is
[`14ca6c992e04c4889d8c4ff0772e7c28c1a00726`](https://github.com/KhaiHoanMath/binomial-power-sums/tree/14ca6c992e04c4889d8c4ff0772e7c28c1a00726).
All three workflows passed on this exact revision:

| Verification | Result |
| --- | --- |
| [Full Lean build, manuscript entry points, and declaration audits](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49283424633) | Passed |
| [All six main-result component builds](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49283424541) | Passed |
| [Geometry build and kernel/axiom audit](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49283424655) | Passed |

The full project audit examined 28,444 serialized entries in 1,244 project
modules, including the root import module. The continuation audit independently
kernel-checked 6,680 declaration types and 6,662 available bodies in 279
modules. The geometry audit examined 785 entries in 36 modules and replayed
509 types and 503 bodies in its 21 selected continuation modules. These totals
include earlier work; this continuation adds 18 core proof modules and one
geometric specialization. Every new core module also passed a fresh strict
source check with `-DwarningAsError=true`.

The final documentation and citation update changes no Lean source or build
configuration. The remaining unrestricted assertions are not marked complete
by these results.
