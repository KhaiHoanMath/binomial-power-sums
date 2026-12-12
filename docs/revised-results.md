# Lean proofs for the revised manuscript

The numbering here follows *Binomial power sums, monodromy and arithmetic*.
The paper files and the original [comparison](proof-comparison.md) use the
earlier numbering. All names below are relative to `BinomialPowerSums`.
The [entry points](../verification/MainResults.lean) print the Lean statements,
including any remaining hypotheses.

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

The full application still needs that presentation for the truncated
two-variable algebra, the nonvanishing and exact degree of the endpoint
minors, and the passage from the signed minors to a least-order recurrence.
Equality for the **primitive** degree is a further conjecture in the
revision. Common factors beyond the prescribed product could lower it.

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

The general lower bounds for the prescribed multiplicities on primitive
rows, including the resonant cases, still need a proof. The finite checks
through exponent 14 do not establish these uniform assertions.
