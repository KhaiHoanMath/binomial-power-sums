# Lean proofs for the revised manuscript

The numbering here follows *Binomial power sums, monodromy and arithmetic*.
The paper files and the original [comparison](proof-comparison.md) use the
earlier numbering. All names below are relative to `BinomialPowerSums`.
The [entry points](../verification/MainResults.lean) print the Lean statements,
including any remaining hypotheses.

## Scope of the Lean proofs

A label means one family and one exponent $r\ge 3$. The parameter
in `Label.ordinary s` or `Label.alternating s` is $s=r-3$.

| Revised result | What Lean proves without additional mathematical hypotheses |
| --- | --- |
| Theorem 1.5 | Every rational solution basis for a single label. Joint results include both cubics, the ordinary quartic with the alternating cubic, and an independent subfamily meeting every exponent. |
| Proposition 11.3 | Both torus hypersurfaces at $r=2$. For both families at every higher exponent, degree zero is impossible on smooth reduced affine varieties. |
| Theorem 12.1 | The six prescribed jets for the two cubic labels together. For arbitrary collections there is a basis of initial derivatives with lengths given by actual relative degrees. |
| Theorem A.3 | The four degree bounds, existence at degree $D_*$ with all required row factors, and the upper bound for the primitive degree. |
| Proposition A.4 | The prescribed coefficient and certificate divisibilities at all negative rows and the support of the pure row factors. |

The results on the cubics and Appendix A do not require the general
monodromy or relative transcendence degree hypotheses.

## Section 9. Jordan chains

[TensorChains](../BinomialPowerSums/TensorChains.lean) works with the actual
arrays indexed by two copies of `Fin r`. It constructs the chains and
computes the effects of lowering and interchanging the two factors.
[ChainDimensions](../BinomialPowerSums/ChainDimensions.lean) evaluates the
lengths left after the $r$-th power of the lowering map. Keeping just even
indices gives the symmetric contribution.

$$
\sum_{j=0}^{r-1}(r-1-2j)_+=\lfloor r^2/4\rfloor,\qquad
\sum_{0\le j<r,\;2\mid j}(r-1-2j)_+=\lfloor(r+1)^2/8\rfloor.
$$

[TensorChainsRank](../BinomialPowerSums/TensorChainsRank.lean) proves that
these chains form a basis in characteristic zero. The two sums above are
the ranks of the powers on the full and symmetric spaces, respectively.
[TensorChainsSystem](../BinomialPowerSums/TensorChainsSystem.lean) builds
the moment arrays from the binomial coefficients and proves the reduced
system coefficient by coefficient.

### Differential order of the two seeds

For every $r\ge 2$ the two ordinary generating series
$f_r=\sum_{n\ge0} F_r(n)z^n$ and $t_r=\sum_{n\ge0} T_r(n)z^n$ satisfy

$$
\operatorname{ord}_{\mathbb Q(z)}f_r\le\lfloor(r+1)^2/8\rfloor,
\qquad
\operatorname{ord}_{\mathbb Q(z)}t_r\le\lfloor r^2/4\rfloor.
$$

The proof in [ReducedSystem](../BinomialPowerSums/ReducedSystem.lean)
works modulo the span of the reduced coordinates. A map intertwining a
constant endomorphism with multiplication by $1/x$ has zero image,
by Cayley–Hamilton and transcendence of $1/x$. This gives a
derivation-stable space of the required dimension.
[SeedOrder](../BinomialPowerSums/SeedOrder.lean) applies the argument to
the ordinary seed and the signed pullback $t_r(-x^2)$.
[TensorChainsDescent](../BinomialPowerSums/TensorChainsDescent.lean)
restricts the Euler equation to even rows and returns to $z$.
The final declarations are `TensorChains.ordinary_order_upper` and
`TensorChains.alternating_order_upper`.

For both families the orders are exactly one at $r=2$ and two at $r=3$.
[FranelSeedOrder](../BinomialPowerSums/FranelSeedOrder.lean) transfers a
minimal equation of the ordinary cubic seed to the secondary series.
That series has order three, whereas a rational right hand side costs
at most one further differentiation. For alternating cubes,
[DixonElliptic.least_rational_order_two](../BinomialPowerSums/MiddleConstituent.lean)
uses the multiplicity of the indicial root at zero.

The general lower bounds, irreducibility of the seed modules and the
identification of the monodromy groups in Sections 9–10 remain open in Lean.

## Proposition 11.1. Operators with rational output

[InhomogeneousExpansion](../BinomialPowerSums/InhomogeneousExpansion.lean)
proves the ideal identity over $K=\mathbb Q(z)$ for both families. Take
$r\ge 2$, a least-order recurrence of the seed, and any rational solution
$u$ with nonzero germ. For the chosen representative $G$ of $u$, let
$M_f$ be the monic minimal operator of the seed, $\mu$ its order, and
$R=M_fG$. The Lean result `DifferentialBound.InhomogeneousFormula` gives

$$
\{P:PG\in K\}=K[\partial] M_f,\qquad R\in K.
$$

If $R=0$ then $M_f$ is minimal for $G$. Otherwise the monic operator
$(\partial-R'/R)M_f$ is minimal, of order $\mu+1$. The two entry points
are `ordinary_inhomogeneous_formula` and `alternating_inhomogeneous_formula`
in the namespace `DifferentialBound`.

One ingredient is specific to these sequences. A backward Euler recurrence
on the seed valid only on a tail can be recovered at every nonnegative
index, with negative indices omitted. For the ordinary sums, use Lucas
congruences on the row at $2p+b$ minus twice the row at $p+b$. The terms
that cross the lower boundary cancel and the surviving multiplier is
$2^r-2$. For the alternating sums the single row at $p+b$ suffices.
This step avoids assuming differential irreducibility of the seed.

[InhomogeneousConsequences](../BinomialPowerSums/InhomogeneousConsequences.lean)
extends the ideal and order calculations to $\mathbb C(z)$. It also proves
uniqueness of the expansion in companions plus a polynomial $H$ accounting
for the initial terms. The criterion
$R=0\iff H=0\ \text{and}\ J\le\lfloor(r-2)/4\rfloor$ follows from
`SeedSolutionSpan`, the assertion about the formal solution space of the
seed equation. This assertion remains an input in general.

For $r=2$, `InhomogeneousFormula.central_cases` gives the exact order
one for scalar multiples of the seed and two otherwise. For $r=3$,
[CubicRepresentatives](../BinomialPowerSums/CubicRepresentatives.lean)
proves `InhomogeneousFormula.franel_cases` and
`InhomogeneousFormula.dixon_cases`. A nonzero solution germ has order
two for a representative equal to an exact multiple of the seed and
three otherwise. Both proofs use uniqueness of a formal solution with
prescribed constant term for the self-adjoint equation.

## Proposition 11.3. Middle cohomology

[MiddleConstituent](../BinomialPowerSums/MiddleConstituent.lean) proves
the following two concrete results for the minimal differential modules.

* At $r=2$ both seeds give the same simple rank-one subquotient of
  the degree-zero de Rham connection of the central binomial cover.
  The file also proves projectivity of this cover.
* At $r=3$ the alternating seed gives a rank-two horizontal subquotient
  of the degree-one Čech–de Rham connection on the Dixon cubic.

For exponent two, [the Laurent presentations](../BinomialPowerSums/MiddleConstituentModels.lean)
identify the actual coordinate algebras of the ordinary and alternating
hypersurfaces. Over $K=\mathbb Q(z)$ these are fields of degrees two
and four. The signed coordinate $v$ maps to the ordinary coordinate by
$u=-v^2$. The proof computes the kernels and surjectivity of the two
maps from the Laurent ring. [The comparison in degree zero](../BinomialPowerSums/MiddleConstituentEtale.lean)
identifies the connection on hypercohomology with the extended
derivation of the field. The theorem `CentralBinomialGeometry.Torus.middle_two`
gives the minimal module as a subquotient for both projective
hypersurfaces and proves minimality.

[MiddleConstituentPeriods](../BinomialPowerSums/MiddleConstituentPeriods.lean)
proves `ordinary_finite_spectrum_iff` and `alternating_finite_spectrum_iff`.
Among exponents $r\ge 2$, only $r=2$ permits this realization on the
spectrum of a finite extension of $K$. A finite-dimensional degree-zero
connection admitting separating evaluations in finite extensions has
only algebraic scalar solutions in $\mathbb Q((z))$ on its subquotients.
The seed itself is a scalar solution of the least operator and is
transcendental for every higher exponent.
[The chart criterion](../BinomialPowerSums/MiddleConstituentEvaluation.lean)
derives separation from the absolute differential identity on reduced
finite-type charts. The general scheme statement
`higher_seeds_exclude_degree_zero_of_charts` takes this local description
and finite dimensionality as hypotheses.

On a smooth reduced affine $K$-scheme, these hypotheses are theorems.
[MiddleConstituentAffine](../BinomialPowerSums/MiddleConstituentAffine.lean)
derives the chart identity from the Katz–Oda connection.
[MiddleConstituentClosed](../BinomialPowerSums/MiddleConstituentClosed.lean)
shows that relatively closed functions are algebraic on each irreducible
component. Evaluating at one closed point per component detects these
functions and proves finite dimensionality. Thus
[MiddleConstituentAffineSeeds](../BinomialPowerSums/MiddleConstituentAffineSeeds.lean)
proves `AffineZeroEvaluation.higher_seeds_exclude_affine_degree_zero`
for both families and all $r\ge3$. The extension to arbitrary smooth
varieties in degree zero still requires jointly injective horizontal
restriction maps to finitely many such charts.

For general $q=r-2$, `PeriodSubquotient.Connection.Simple.middle_degree_of_residues`
proves that a simple constituent lifts through the residue sequences to a
projective realization in degree $q$, and that no smaller smooth degree
works, under the displayed hypotheses. The proof uses the long monodromy
block to exclude all lower-degree terms in the residue tower. The
general application still needs the period comparison, the exact residue
and compactification data, simplicity, the local block and the monodromy
bound for open varieties. The earlier geometric-origin result alone
does not specify the minimal degree.

## Theorems 1.5 and 12.1. Companion derivatives

### Independence for an entire solution space

For a single label, [SeedTranscendence](../BinomialPowerSums/SeedTranscendence.lean)
proves `LucasRelations.representatives_independent`. This applies to all
$r\ge3$ and allows arbitrary rational changes of basis and arbitrary
finite changes to the representatives. [SeedFamilies](../BinomialPowerSums/SeedFamilies.lean)
gives `minimal_basis` directly for any minimal recurrence. Its
`pair_bases` also treats the ordinary space at $r=3$ or $4$ together
with the alternating space at $r=3$.

The proof for one label has three steps.

1. [Formal Lucas identities](../BinomialPowerSums/SeedDigits.lean) and
   [Cartier extraction](../BinomialPowerSums/SeedCartierTransfer.lean)
   show that algebraicity would make two different powers of the seed
   rationally proportional. The relation descends from $\mathbb C(z)$
   to integral polynomial coefficients. In a minimal relation the
   two-by-two minors vanish. After extraction the polynomial degrees
   are uniformly bounded. This lets one transfer the linear constraints
   on their constant terms to all sufficiently large primes.
2. A rational quotient of two powers gives a first-order differential
   equation. By Proposition 11.1, the same operator acting on the first
   positive companion would have rational output. Hence its Wronskian
   with the seed would be a rational multiple of the seed. In the
   ordinary case the denominator exponent at index $p$ is two, so
   differentiation leaves an obstruction. In the alternating case the
   first exceptional index $(p+1)/2$ is smaller than $p$. See
   [SeedWronskian](../BinomialPowerSums/SeedWronskian.lean) and
   [SeedOrderLower](../BinomialPowerSums/SeedOrderLower.lean).
   The alternating cube has no positive companion. Its differential
   order is already known to be two.
3. [PrimeJetIndependence](../BinomialPowerSums/PrimeJetIndependence.lean)
   separates every positive index $j$ from the field of all seed
   derivatives and all derivatives at earlier stages. The stage is
   $(1,j)$ for ordinary rows and $(2,j)$ for alternating rows, ordered
   lexicographically. The argument compares denominators near the
   first exceptional coefficient after differentiating a polynomial
   relation of least degree. The theorem `rows_independent` works for
   any selection of distinct positive stages, even across exponents.

For the two-label result, [SeedPair](../BinomialPowerSums/SeedPair.lean)
rules out rational quotients of distinct monomials in the two seeds.
At $1/27$ the Dixon series diverges logarithmically, while the ordinary
cubic and quartic series each have a finite positive limit.

### Explicit cubic bases

[PrimeJetCubicPair](../BinomialPowerSums/PrimeJetCubicPair.lean) proves
`PrimeJet.CubicPair.transcendence_basis` for the manuscript's actual
tuple in the field of all derivatives. Writing $F,T$ for the cubic
seeds and $U$ for the second ordinary series, the six entries are

$$F,\ F',\ U,\ U',\ T,\ T'.$$

The ordinary degree is four, the alternating degree is two, and the
joint degree is six. The self-adjoint equations imply that the six
entries generate the whole field. For independence, the proof first
uses the logarithmic behavior of the two seeds at their dominant
singularities. A [Riccati calculation](../BinomialPowerSums/PrimeJetRiccati.lean)
and the vanishing of the residue of a Laurent derivative separate
each seed from its logarithmic derivative. The Dixon argument works
over the field generated by all derivatives of the ordinary seeds
through exponent four. In the [Wronskian calculation](../BinomialPowerSums/PrimeJetWronskian.lean)
the normalized Wronskian has derivative $F$ and denominator exponent one
at index $p$, whereas $U$ has exponent two. This adds the two entries
$U,U'$ over the field of all seed derivatives.

[PrimeJetCubicRepresentatives](../BinomialPowerSums/PrimeJetCubicRepresentatives.lean)
proves joint independence of the six entries after both rational changes
of basis and finite changes of representatives.
[PrimeJetBeyondCubes](../BinomialPowerSums/PrimeJetBeyondCubes.lean)
proves `PrimeJet.all_exponents`. The six cubic jets remain independent
together with the last ordinary companion of each odd exponent $r\ge5$
and the last alternating companion of each even exponent $r\ge4$.

### General derivative fields

[CompanionJets](../BinomialPowerSums/CompanionJets.lean) proves
`CompanionJets.initial_derivatives_basis` for a differential field of
characteristic zero with a derivation-stable base field. If the successive
derivatives of $y$ generate the field and its transcendence degree is $s$,
the first $s$ entries $y, Dy,\ldots,D^{s-1}y$ are a transcendence basis.
The proof differentiates the first algebraic relation. Separability
puts the next derivative in the field already generated, and induction
controls every later derivative.

[CompanionJetsTower](../BinomialPowerSums/CompanionJetsTower.lean)
and [CompanionJetsBasis](../BinomialPowerSums/CompanionJetsBasis.lean)
iterate this argument over differential fields. The specialization to
actual companion series in $\mathbb C((z))$ is in
[CompanionJetsCriterion](../BinomialPowerSums/CompanionJetsCriterion.lean).
Write $w$ for the recurrence width, $d$ for the predicted order of the
seed, $h=1+\lfloor(r-2)/4\rfloor$, and $c=1$ for even $r$, $0$ otherwise.
The selected list for companion $j$, starting at derivative zero, has
length $d-j-c$ for $j<h$ and $d$ thereafter.
[CompanionJetsCount](../BinomialPowerSums/CompanionJetsCount.lean) sums
these lengths to $wd-\binom h2-ch$.

There is an unconditional basis theorem with **actual relative degrees**
in place of the predicted lengths. In any injective enumeration of the
companions by natural numbers, let $E_i$ be the extension of the rational
function field generated by all derivatives of preceding rows. Put

$$s_i=\operatorname{trdeg}_{E_i} E_i(y_i,y_i',y_i'',\ldots).$$

[SeedJetEquation](../BinomialPowerSums/SeedJetEquation.lean) proves a
common monic inhomogeneous equation for all nonzero rational solution
germs of each label. [SeedJetBounds](../BinomialPowerSums/SeedJetBounds.lean)
proves $s_i\le d$ and generation by the first $d$ derivatives in each
row, starting at order zero. For a single label the transcendence degree
lies between $w$ and $wd$.
[SeedJetEnumeration](../BinomialPowerSums/SeedJetEnumeration.lean)
proves that the first $s_i$ entries of each row form a transcendence
basis for any collection of labels. The extension to infinitely many
rows uses finite prefixes, which preserve the predecessor fields.
[SeedJetGlobalBasis](../BinomialPowerSums/SeedJetGlobalBasis.lean)
gives an explicit enumeration and verifies $s_i=2$ for all three cubic
rows in the full field. For a single label, [SeedJetLengths](../BinomialPowerSums/SeedJetLengths.lean)
proves positivity of every length in this enumeration.
[PrimeJetCountable](../BinomialPowerSums/PrimeJetCountable.lean)
proves that the transcendence degree for every infinite set of labels
is $\aleph_0$.

The full statements of Theorems 1.5 and 12.1 remain open in Lean.
Different exponents can have the same positive stage. The separation
argument alone does not establish joint independence in this case.
The remaining input `CompanionJets.DegreeSteps` says that, for every
finite selection of labels, one can order the companions so that the
successive relative transcendence degrees of the fields generated by
all derivatives are exactly these lengths. Given this input, Lean proves

* `DegreeSteps.transcendence_basis` and `DegreeSteps.trdeg_eq` for a finite
  set of labels,
* [DegreeSteps.all_labels](../BinomialPowerSums/CompanionJetsGlobal.lean)
  for the infinite family, using finite support for maximality, and
* [all_minimal_recurrences](../BinomialPowerSums/CompanionJetsRepresentatives.lean)
  applied to `DegreeSteps.finite_jets` for arbitrary representatives of
  rational bases of the minimal recurrence spaces in both families.

[CompanionJetsGroup](../BinomialPowerSums/CompanionJetsGroup.lean)
proves the separation of the leading spectral values for $r\ge 3$.
It also proves the group product criterion, the stabilizer dimension
calculation and a criterion for fullness of the translation space.
These lemmas have explicit representation-theoretic hypotheses. Applying
them to the actual monodromy groups and computing the Picard–Vessiot
increments remain necessary to discharge `DegreeSteps`.

## Proposition A.1. Bivariate certificates

[CertificateSupport](../BinomialPowerSums/CertificateSupport.lean)
proves the proposition for both families. Here $n$ is the actual
binomial row, $q=1$ in the ordinary case and $q=2$ in the signed case.
For a minimum-width recurrence with polynomial rows $p_i$ and nonzero
endpoints, put $D=\max_i\deg p_i$ and $L=qm$. The unique rational
certificate is reduced in $\mathbb Q[n,k]$, with denominator
$\prod_{j=1}^{L}(n-k+j)^r$ and numerator $A$ divisible by $k^r$. Its degrees are

$$
\deg_k A=rL+\mathbf{1}_{\varepsilon(-1)^r=1},\qquad
\deg_n A=D+r(L-1)-\mathbf{1}_{\varepsilon=1,\,6\mid r}.
$$

Use `RationalCertificate.ordinary_bidegree` for $r\ge 1$ or
`RationalCertificate.alternating_bidegree` for $r\ge 2$, together with
`RationalCertificate.PolynomialCertificate.reduced`.

## Theorem A.3. Cofactor degrees

Let $q=1$ for the ordinary sums and $q=2$ for the signed rows. Write
$L=qm$, $M=L-j$. The Lean index $M$ begins at zero.
[The degree calculation](../BinomialPowerSums/CofactorDegrees.lean) proves
the weighted determinant bound by summing the entry estimates along each
permutation. It combines divisibilities at distinct negative integers in
$\mathbb Q[n]$, removes the common product, and bounds the degree of each
nonzero quotient. The hypothesis on nonzero entries permits negative
bounds at the forced zeros.

The four evaluations of $D_0-\sum_j B_j+\sum_j(d_j)_+$ are unconditional.
The identities are stated over the integers after clearing denominators.

| Family | Exponent | Identity | Declaration in `Cofactor` |
| --- | --- | --- | --- |
| Ordinary | $2m$ | $3D_*=m^3-m+3$ | `degree_ordinary_even` |
| Ordinary | $2m-1$ | $6D_*=2m^3-3m^2+4m-3(m\bmod 2)$ | `degree_ordinary_odd` |
| Alternating | $2m$ | $3D_*=m(2m^2+1)$ | `degree_alternating_even` |
| Alternating | $2m+1$ | $3D_*=2m^3+3m^2-2m+3$ | `degree_alternating_odd` |

[CofactorDivisibility](../BinomialPowerSums/CofactorDivisibility.lean)
proves the determinant divisibility over a commutative ring from a
surjection onto a sum of cyclic modules. The proof lifts the surjection
and the standard generators to matrices. An auxiliary determinant
then accounts for the exceptional columns without choosing Smith
coordinates.

[CofactorDivisibilityEvaluation](../BinomialPowerSums/CofactorDivisibilityEvaluation.lean)
defines the actual centered matrix, proves the entry bounds, constructs
the local evaluation, and proves the polynomial identity for the signed
minors in `centered_kernel`. The theorem `centered_minor_estimate` proves
the common and residual divisibilities and the bound for each nonzero
quotient given a presentation of the local algebra. In particular it
requires a linear map onto the listed cyclic summands that is surjective
on the specified parity eigenspace.

[CofactorTensorRing](../BinomialPowerSums/CofactorTensorRing.lean) and
[CofactorChainMap](../BinomialPowerSums/CofactorChainMap.lean) construct
this presentation in the tensor product of two truncated polynomial
algebras. The reversed monomial basis identifies multiplication by
$x+y$ with the lowering operator. Projection along each retained chain
gives the cyclic quotient. The resulting `Cofactor.signed_minor_bound`
has no presentation hypothesis.

[CofactorRowSum](../BinomialPowerSums/CofactorRowSum.lean) sums the
polynomial identity on a finite binomial row, including both endpoints.
A vanishing first minor would give a shorter recurrence or a relation
between the difference columns alone. Minimality and the kernel
calculation exclude both possibilities. Removing the common product
gives a nonzero recurrence of the least width and degree at most $D_*$.
If necessary, multiplication by a power of $n$ raises the degree to
$D_*$ without altering the orders at negative integers. This proves the
existence assertion without requiring an exact leading-term calculation
for the raw minors.

[CofactorRecurrence](../BinomialPowerSums/CofactorRecurrence.lean) gives
`ordinary_degree_witness` and `alternating_degree_witness`. Each witness
includes both endpoint conditions, the recurrence, the degree equality
and the prescribed row factors. For $d_j=r-1-(4/q)(L-j)$, these are

$$
(n+j)^{(-d_j)_+}\mid p_a\quad(qa<j),\qquad
(n+j)^{(d_j)_+}\mid p_a\quad(qa\ge j).
$$

[BostanBound](../BinomialPowerSums/BostanBound.lean) applies the
divisibility of any least-width vector by a primitive one. Its four
entry points are `bostan_even`, `bostan_odd`, `alternating_even_bound`
and `alternating_odd_bound`. They prove the upper bounds for an
arbitrary primitive recurrence. Equality of the primitive degree with
$D_*$ remains conjectural.

## Proposition A.4. Negative rows

[NegativeRowVanishing](../BinomialPowerSums/NegativeRowVanishing.lean) proves
`NegativeRow.initial_coefficient`. If $u^d\mid W$ in $\mathbb Q[k][u]$ and
$k^r$ divides every coefficient of $(k-u)^rW$ below $u^r$, then

$$
k^{\lfloor(r-d)/2\rfloor}\mid [u^d] W.
$$

The proof isolates a homogeneous component, bounds its support and applies
a sparse multiplicity estimate proved by eliminating monomials with the
Euler derivation.

[PositiveProductMinors](../BinomialPowerSums/PositiveProductMinors.lean)
gives a direct proof of strict positivity for the evaluation determinants
that occur after separating the two parities. Write
$Q_b(x)=\prod_{i<b}(x+c_i)$ with $c_i\ge0$. For strictly increasing
indices $a_i$ and strictly increasing positive nodes $x_j$, the matrix
$Q_{a_i}(x_j)$ has positive determinant. Repeated constants are allowed.
Normalize each row at $x_0$. Subtracting successive normalized rows uses

$$
\frac{Q_b(y)}{Q_b(x)}-\frac{Q_a(y)}{Q_a(x)}
=(y-x)\sum_{i=a}^{b-1}\frac{Q_i(y)}{Q_{i+1}(x)}.
$$

The index intervals in the new rows are disjoint and ordered. Expansion
in the rows leaves a positive sum of smaller determinants, so induction
applies directly.

For a primitive row, `RationalCertificate.RowIdentity.primitive_factor_dvd`
proves that every factor of the numerator depending only on $n$ divides
$\prod_{j=1}^{L}(n+j)^r$. Thus the support assertion in Proposition A.4
holds, with multiplicities bounded by $r$. For both signs,
`RowIdentity.lower_shifts` deduces the lower-shift divisibilities from
a factor of the certificate. In the nonresonant cases (ordinary odd or
alternating even), `RowIdentity.negative_row_iff` proves the converse for
each prescribed power at most $r$. The theorem
`PolynomialCertificate.negative_product` assembles the simultaneous product
from those coefficient bounds.

[CertificateNegativeBlock](../BinomialPowerSums/CertificateNegativeBlock.lean)
works modulo $(n+j)^r$ to obtain the local polynomial numerator. A
first nonzero term below the predicted order would give a polynomial
difference with an antidifference vanishing at the origin to the order
calculated above. [NegativeContour](../BinomialPowerSums/NegativeContour.lean)
annihilates this difference by integrating against
$\cos(\pi z)^c/\sin(\pi z)^\ell$ on vertical lines. The proof supplies
the removable extensions at integer poles, the decay estimates and
the contour shifts. Centering each rising product leads to a mixed
moment determinant with nodes $1/\cosh^2(\pi y)$ and
$-1/\sinh^2(\pi y)$. The determinant is nonzero by
[MixedProductMoments](../BinomialPowerSums/MixedProductMoments.lean).
[CenteredMixedMoments](../BinomialPowerSums/CenteredMixedMoments.lean)
therefore separates the lower shifts.

[NegativeSeparation](../BinomialPowerSums/NegativeSeparation.lean)
proves `ordinary_bounds` and `alternating_bounds` for any certificate
at the respective least width, including the resonant cases. With
$e_j=(-d_j)_+$ this gives

$$
(n+j)^{e_j}\mid p_a\quad(qa<j),\qquad
k^r\prod_{j=1}^{L}(n+j)^{e_j}\mid A(n,k).
$$

[PrimitiveCertificate](../BinomialPowerSums/PrimitiveCertificate.lean)
collects the conclusions on the same primitive row. Start with
`RationalCertificate.ordinary_certificate_exists` for $r\ge1$ or
`RationalCertificate.alternating_certificate_exists` for $r\ge2$.
For a specified primitive recurrence use `ordinary_primitive_bounds`
or `alternating_primitive_bounds`. In the signed family the polynomial
row variable is twice the sequence index and the shift carries the
factor $(-1)^a$.
