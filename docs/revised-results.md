# Lean proofs for the revised manuscript

For the current statements, go to the [report on invariant forms and derivative bases](formalization-classical-images-2026-12-15.md) or the [table of results](#scope-of-the-lean-proofs).

The [13 December formalization update](formalization-2026-12-13.md)
records the new cubic compactifications, unrestricted companion linear
independence (including an arbitrary selected derivative per companion),
higher normalized seed fields, and exact fifth-power differential orders.
It states separately the remaining general assertions.

The [continuation](formalization-continuation-2026-12-13.md) adds
arbitrary increasing triples of ordinary first companions, the four
ordinary exponents $3,4,5,6$, a simultaneous mixed family with five
companions at its first positive index, actual quartic and fifth-power formal local
blocks, simplicity of the fifth-power minimal module over $\mathbb Q(z)$,
a full local solution system, and degree-sensitive comparison on the
resolved boundary.
The [preceding continuation](formalization-unbounded-2026-12-13.md) adds one jointly independent selection with infinite coincident multiplicity in both families at every positive index simultaneously, simplicity of the full actual $F_5$ derivative span over $\mathbb C(z)$, and smoothness, integrality and nonemptiness of both defining torus hypersurfaces for every exponent $r\ge2$. The remaining general assertions are listed in the scope table below.

The [prescribed-exponent continuation](formalization-prescribed-2026-12-13.md)
adds every prescribed ordinary exponent at each fixed positive index,
cofinite extension in both families, derivative-pair independence, and
smooth proper realizations with explicit degree bounds.

The [mixed-space continuation](formalization-mixed-spaces-2026-12-13.md) adds complete prescribed eight-space families, all last companions of both signs, arbitrary signed triples at a common index, the actual fifth-power differential solution field and its faithful symplectic automorphism action, finite projective embeddings over affine bases, and exact middle dimensions in proper residue realizations.

The [14 December continuation](formalization-uniform-projective-2026-12-14.md)
adds arbitrary prescribed signed quadruples, uniform finite signed families
above one cutoff, differential comparison of the actual fifth-power origin
and conifold solution fields, absolute projectivity of the resolved
compactifications, and simplicity of the ordinary quartic connection.

The [Galois-descent continuation](formalization-galois-descent-2026-12-14.md) proves the full actual fifth-power symplectic image, every shifted four-derivative transcendence basis for its seed field, prescribed alternating quintuples and their uniform finite-tail extensions, and quartic simplicity over $\mathbb C(z)$.

The numbering here follows the accompanying *Binomial power sums, monodromy and arithmetic*.
The [construction notes](proof-comparison.md) explain the different formal
proof routes. All names below are relative to `BinomialPowerSums`.
The [mixed-field continuation](formalization-mixed-fields-2026-12-14.md) adds mixed variable-index families, uniform independence after finite adjunction and over complete fixed derivative fields, arbitrary fifth-power solution families with exact degree four times their rational germ rank, and projective filtrations without seed simplicity.

The [individual-index and companion-basis continuation](formalization-companion-bases-2026-12-14.md) adds arbitrary individual ordinary indices at distinct exponents at least five, at most six prescribed signed exponents with individual admissible indices, and the complete twelve-coordinate ordinary fifth-power companion field. The [monodromy audit](middle-degree-monodromy-audit-2026-12-14.md) records the remaining sharp-degree comparison.

The [orthogonal-affine continuation](formalization-orthogonal-affine-2026-12-14.md) proves the full actual quartic orthogonal group, the exact quartic homogeneous-solution criterion for every rational representative, the fifth-power augmented affine Galois group, complete prescribed nine-space bases, and general formal factorial-restoration and Bessel classifications.

The [15 December continuation](formalization-bessel-fields-2026-12-15.md) proves complete Bessel bases and actual companion identities, both all-exponent restored product-space dimension formulas over $\mathbb Q$, rational quartic derivative fields of degree $3d-e$, arbitrary finite three-family interleavings of ordinary cubic, ordinary quartic, and alternating-cubic representatives with degree $2d_3+3d_4-e_4+2\delta$, and exact successive relative transcendence degrees. It also supplies complete formal nilpotent-residue solution spaces, their exact monodromy kernels, and a joint quartic/fifth-power homogeneous local action. The seed-annihilator propagation and geometric local-monodromy comparison remain explicit boundaries.

The [relative-field continuation](formalization-relative-fields-2026-12-15.md) extends both restored-product ranks and Taylor classifications to every characteristic-zero coefficient field. It proves complete anchored ordinary companion blocks with individually prescribed background companions, exact value-field classifications for arbitrary finite rational mixtures of the nine full spaces, and full relative fifth symplectic action over the complete homogeneous or augmented quartic factor. The fifth seed contributes relative derivative degree four over either base. All three fifth companions contribute relative degree twelve over the complete augmented quartic factor, with independently shifted quartets as rational coordinates. The complete canonical ordinary quartic–fifth derivative collection has degree seventeen and exact successive increments in every order. Finite rational mixtures in the infinite anchored span also have exact germ-rank value-field classifications.

The [entry points](../verification/MainResults.lean) print the Lean statements,
including any remaining hypotheses.

The [sharp-order continuation](formalization-derivative-separation-2026-12-15.md) proves the lower bounds by propagating a scalar equation to every factorial-restored logarithmic product, then bounding the kernel using its first nonzero Euler row. It also covers simplicity, variable ordinary pairs, arbitrary quartic–fifth sums and single projective realizations.

The [preceding seed action report](formalization-seed-actions-2026-12-15.md) gives the formal origin action, unipotent irreducibility tests and ramified index.

## Scope of the Lean proofs

A label means one family and one exponent $r\ge 3$. The parameter
in `Label.ordinary s` or `Label.alternating s` is $s=r-3$.

| Revised result | What Lean proves without additional mathematical hypotheses |
| --- | --- |
| Theorem 1.4 | Exact grades, geometric origin, sharp seed orders, both canonical Taylor spans, the rational representative dichotomy and seed simplicity. Both signs have faithful irreducible representations with complete Jordan bases at zero and a nondegenerate pairing of sign $(-1)^r$. Lean proves the full images for both signs at $r=2,3,4$ and for the ordinary fifth powers. Identification in all higher ranks remains open. |
| Theorem 1.5 | All ordinary spaces for $3\le r\le7$ together, at least 24 of 25 canonical entries for both signs in that range, every last companion and arbitrary pairs of positive alternating indices at distinct exponents. The signed schedule restriction need only be tested on exponents with at least three selected positive indices. General repeated intermediate positions across both signs remain open. |
| Proposition 11.3 | Smooth affine seed realizations in degree $r-2$, a smooth projective realization in degree at most $r-2$, and sharp degrees for $r=2,3$. The ramified local index is $r-1$ for both signs. Every lower power of Euler curvature has a unit Laurent coefficient for all sufficiently large primes, in any fixed basis of a connection with the seed as a subquotient. The geometric comparison in positive degree remains open. |
| Theorem 12.1 | The prescribed tuple contains a transcendence basis for every label set. Its length bounds the transcendence degree from above in finite selections. Complete degrees and bases hold for $F_3,F_4,F_5,T_3$ together, with 23 independent jets. The $T_4$ seed has transcendence degree three. A matching lower bound for arbitrary finite sets is equivalent to the full theorem. |
| Theorem A.3 | The four degree bounds, existence at degree $D_*$ with all required row factors, and the upper bound for the primitive degree. |
| Proposition A.4 | The prescribed coefficient and certificate divisibilities at all negative rows and the support of the pure row factors. |

The results on the cubics and Appendix A do not require the general
monodromy or relative transcendence degree hypotheses.

## Section 9. Jordan chains

[SeedDualInvariant](../BinomialPowerSums/SeedDualInvariant.lean) supplies the invariant form for every exponent. [SeedClassical](../BinomialPowerSums/SeedClassical.lean) proves the full $\mathrm O_4(\mathbb C)$ image for $T_4$ and recovers $\mathrm{Sp}_4(\mathbb C)$ for $F_5$ in the same representation. [SeedClassicalCritical](../BinomialPowerSums/SeedClassicalCritical.lean) gives a polynomial test at a singularity of the minimal equation. Its general use still requires the indicated polynomial data and irreducibility. See [the group argument](formalization-classical-images-2026-12-15.md#the-pairing-and-the-classical-images).

[SeedJordanKernel](../BinomialPowerSums/SeedJordanKernel.lean) gives the full Jordan bases on the formal solution kernels. [SeedGaloisOrigin](../BinomialPowerSums/SeedGaloisOrigin.lean) realizes the same block patterns inside the differential automorphisms of the generated fields. For ordinary rows the blocks have lengths $r-1-2j>0$ at even $j$, all with eigenvalue one. Alternating rows have all positive lengths with eigenvalue $(-1)^j$. [SeedJordanCriterion](../BinomialPowerSums/SeedJordanCriterion.lean) isolates the remaining hypotheses for a symplectic image. [SeedJordanPrime](../BinomialPowerSums/SeedJordanPrime.lean) and [SeedJordanTwicePrime](../BinomialPowerSums/SeedJordanTwicePrime.lean) prove irreducibility under the unipotents for ordinary $r=4p-1$ and alternating $r=2p$ with $p$ prime.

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

For every $r\ge 2$ the two generating series
$f_r=\sum_{n\ge0} F_r(n)z^n$ and $t_r=\sum_{n\ge0} T_r(n)z^n$ satisfy

$$
\operatorname{ord}_{\mathbb Q(z)}f_r=\lfloor(r+1)^2/8\rfloor,
\qquad
\operatorname{ord}_{\mathbb Q(z)}t_r=\lfloor r^2/4\rfloor.
$$

For the upper bounds, [ReducedSystem](../BinomialPowerSums/ReducedSystem.lean)
works modulo the span of the reduced coordinates. A map intertwining a
constant endomorphism with multiplication by $1/x$ has zero image,
by Cayley–Hamilton and transcendence of $1/x$. This gives a
derivation-stable space of the required dimension.
[SeedOrder](../BinomialPowerSums/SeedOrder.lean) applies the argument to
the ordinary seed and the signed pullback $t_r(-x^2)$.
[TensorChainsDescent](../BinomialPowerSums/TensorChainsDescent.lean)
restricts the Euler equation to even rows and returns to $z$.
The upper-bound declarations are `TensorChains.ordinary_order_upper` and
`TensorChains.alternating_order_upper`.

The matching general lower bounds and complex irreducibility are proved in [SeedSharpOrders](../BinomialPowerSums/SeedSharpOrders.lean) and [ComplexSeedSimple](../BinomialPowerSums/ComplexSeedSimple.lean). The earlier independent proofs for small exponents are useful checks.

For both families the orders are exactly one at $r=2$ and two at $r=3$.
[FranelSeedOrder](../BinomialPowerSums/FranelSeedOrder.lean) transfers a
minimal equation of the ordinary cubic seed to the secondary series.
That series has order three, whereas a rational right hand side costs
at most one further differentiation. For alternating cubes,
[DixonElliptic.least_rational_order_two](../BinomialPowerSums/MiddleConstituent.lean)
uses the multiplicity of the indicial root at zero.

[QuarticJetOrder](../BinomialPowerSums/QuarticJetOrder.lean) proves that
the ordinary quartic seed has exact order three and its canonical second
row has exact order four over both $\mathbb Q(z)$ and $\mathbb C(z)$.
The least order with rational output is three for every representative
of a nonzero rational solution germ of the ordinary quartic recurrence.

Uniform arithmetic lower bounds are proved in
[SeedArithmeticLower](../BinomialPowerSums/SeedArithmeticLower.lean),
and the ordinary fifth-power seed has exact differential order four and
a simple derivative module over $\mathbb C(z)$. For all exponents $r\ge2$,
[SeedSharpOrders](../BinomialPowerSums/SeedSharpOrders.lean) proves both sharp
orders, and [SeedPropagationSeeds](../BinomialPowerSums/SeedPropagationSeeds.lean)
proves simplicity over $\mathbb Q(z)$. [ComplexSeedSimple](../BinomialPowerSums/ComplexSeedSimple.lean)
proves simplicity of the actual Laurent derivative modules over $\mathbb C(z)$
and excludes factorizations into two lower-order differential operators
over this field for either sign, in the original variable. The
general monodromy-group identifications remain open.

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
seed equation. [SeedSharpTaylor](../BinomialPowerSums/SeedSharpTaylor.lean) proves this assertion for both signs at every exponent at least two. [SeedSharpRepresentatives](../BinomialPowerSums/SeedSharpRepresentatives.lean) gives the exact orders, including arbitrary finite changes.

For $r=2$, `InhomogeneousFormula.central_cases` gives the exact order
one for scalar multiples of the seed and two otherwise. For $r=3$,
[CubicRepresentatives](../BinomialPowerSums/CubicRepresentatives.lean)
proves `InhomogeneousFormula.franel_cases` and
`InhomogeneousFormula.dixon_cases`. A nonzero solution germ has order
two for a representative equal to an exact multiple of the seed and
three otherwise. Both proofs use uniqueness of a formal solution with
prescribed constant term for the self-adjoint equation.

For the ordinary quartic, [SeedQuarticContinuation](../BinomialPowerSums/SeedQuarticContinuation.lean)
now discharges `SeedSolutionSpan`: every formal Taylor solution of the actual
quartic seed equation is a scalar seed. A rational representative of a nonzero
quartic recurrence germ has exact order three precisely when
$u_n=u_0F_4(n)$ for every $n$, and exact order four otherwise, over both
$\mathbb Q(z)$ and $\mathbb C(z)$. Finite-prefix changes are included.
The [orthogonal-affine continuation](formalization-orthogonal-affine-2026-12-14.md)
also proves bijective factorial restoration and the complete formal local
Bessel classification for every exponent. The general solution-space proof now uses polynomial jet relations and the indicial dimension bound.

## Proposition 11.3. Middle cohomology

[GeometricDegreeFree](../BinomialPowerSums/GeometricDegreeFree.lean) gives an arithmetic alternative to the local monodromy comparison. For every $0<j<r-2$ it requires a free model for the geometric connection with compatible reduction detecting boundaries at arbitrarily large primes. The [obstruction on the seed](../BinomialPowerSums/GeometricDegreePrimes.lean), the [filtered cochain argument](../BinomialPowerSums/GeometricDegreeFiltered.lean) and the [two-chart calculation](../BinomialPowerSums/GeometricDegreeCurve.lean) are proved. The existence of the required reductions for general smooth models is still open.

For either minimal seed equation the least exponent annihilating the nilpotent residue after ramification is $r-1$. On the cover $z=t^e$ the ordinary equation has a full logarithmic solution system for every $e>0$. For the alternating equation this holds exactly when $r\le3$ or $e$ is even. [SeedRamifiedClassification](../BinomialPowerSums/SeedRamifiedClassification.lean) proves both directions. [SeedRamifiedMiddle](../BinomialPowerSums/SeedRamifiedMiddle.lean) spells out the required geometric monodromy bound in degrees $0<j<r-2$.

The [literal generic hypersurfaces](formalization-unbounded-2026-12-13.md#the-literal-generic-hypersurfaces)
are smooth, integral and nonempty for every exponent $r\ge2$, with
relative dimension $r-2$. Their first logarithmic residue is horizontal
and takes degree $r-1$ to degree $r-2$ on the actual hypersurface.
The actual seed period is now connected to this intrinsic logarithmic
cohomology. Every simple seed constituent lies either in degree $r-1$
on the ambient torus or in degree $r-2$ on the literal hypersurface.
The ambient term is now excluded for every nonscalar simple constituent,
using its actual scalar top-cohomology calculation.
[FifthTorusMiddle](../geometry/BoundaryStrata/FifthTorusMiddle.lean)
discharges the simplicity and nonscalar inputs for the actual ordinary
fifth-power minimal module, placing it in degree three on its original
smooth affine hypersurface. The projective realization is supplied below;
the sharp minimality step remains. [TorusProperDegree](../geometry/BoundaryStrata/TorusProperDegree.lean)
now supplies an unconditional smooth proper realization of that module
in some degree $m$ with $1\le m\le3$. Its general endpoint applies to
any nonscalar simple seed constituent and retains the bound $m\le r-2$.
[SmoothAffineCompactification](../geometry/BoundaryStrata/SmoothAffineCompactification.lean)
preserves the entire original smooth affine open, and
[SmoothAffineComparison](../geometry/BoundaryStrata/SmoothAffineComparison.lean)
proves the horizontal comparison without a global freeness assumption on
differential forms. [TorusProjectiveDegree](../geometry/BoundaryStrata/TorusProjectiveDegree.lean)
now proves projectivity of the complete resolved structural map and of the
realizing strata, with finite projective-space embeddings. It upgrades the
proper bounds to projective bounds while retaining equality between degree
and relative dimension. [QuarticSimple](../BinomialPowerSums/QuarticSimple.lean)
proves simplicity of the actual rank-three quartic connection;
[QuarticProjectiveDegree](../geometry/BoundaryStrata/QuarticProjectiveDegree.lean)
gives its realization with $1\le m\le2$. Exclusion of the remaining lower
degrees is still open.

The new [degree-sensitive comparison](formalization-continuation-2026-12-13.md#degree-sensitive-geometry)
retains the residue degree on the actual resolved compactification.
A simple constituent in degree $q$ of an affine face has a smooth
proper realization in some degree $n\le q$. Exclusion in all smaller
smooth degrees puts it in degree $q$ on that specific ambient.
The exclusion hypothesis is explicit and remains to be proved
uniformly for the target binomial modules.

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
for both families and all $r\ge3$.

### Smooth varieties and the alternating cubic

[MiddleDescentSeeds](../BinomialPowerSums/MiddleDescentSeeds.lean) removes
the affine restriction. For a smooth quasi-compact scheme over $K$, the
restrictions to finitely many affine charts are horizontal and jointly
injective in degree zero. Thus `MiddleDescent.higher_seeds_exclude_degree_zero`
needs no additional chart or dimension hypotheses. In particular,
[the lower bound](../BinomialPowerSums/MiddleDescentOrder.lean) is sharp
as soon as one obtains a degree-one realization at $r=3$.

For the alternating cubic this realization is proved.
[DixonElliptic.Affine.alternating_three_projective_minimal](../BinomialPowerSums/MiddleDescentDixon.lean)
exhibits the rank-two minimal module as a horizontal subquotient of the
Katz–Oda connection on $H^1_{\rm dR}$ of the smooth projective Dixon
cubic. It proves that one is the least degree among smooth realizations.
The [explicit monic equation](../BinomialPowerSums/MiddleDescentExplicit.lean)
is obtained by dividing

$$
z(1-27z)y''+(1-54z)y'-6y=0
$$

by its leading coefficient. The first two derivatives, starting at
order zero, of every lift of the invariant class are linearly independent.

[MiddleProjectiveDixon](../BinomialPowerSums/MiddleProjectiveDixon.lean)
and [MiddleProjectiveRestriction](../BinomialPowerSums/MiddleProjectiveRestriction.lean)
relate this model to the signed torus. The smooth proper compactification
contains the torus hypersurface as a dense open and has a closed immersion
into $\mathbb P^5$. The [Jacobian calculation](../BinomialPowerSums/MiddleProjectiveJacobian.lean)
identifies a unique residue generating the module of relative differentials.
The pulled-back Dixon differential equals twice this residue. With the
second Weierstrass chart, `DixonElliptic.SignedTorus.signed_residue_class`
gives minus twice the residue class for the restriction of the proper
class over the quadratic extension of constants.

The two structural maps are now compared in
[SignedMiddleTransfer](../BinomialPowerSums/SignedMiddleTransfer.lean).
The signed hypersurface has constant field $L=K(d)$ with $d^2z=-1$;
its compactification is the Dixon curve over $L$, viewed over $K$.
The proof identifies the actual relative de Rham complexes over the
two constant fields, constructs the global regular differential over $K$,
and checks its signed residue restriction. The normalized trace
$\tfrac12\operatorname{Tr}_{L/K}$ commutes with the parameter derivation.
It gives a horizontal period on the scalar-extended étale chart, kills
exact forms, and takes the invariant differential to the full alternating
cubic series. The endpoint
`DixonElliptic.SignedTorus.alternating_three_signed_projective_minimal`
therefore concerns `gaussManinConnection structuralMap 1` itself.

The ordinary cubic is treated in
[OrdinaryMiddleSeries](../BinomialPowerSums/OrdinaryMiddleSeries.lean),
[OrdinaryMiddleModel](../BinomialPowerSums/OrdinaryMiddleModel.lean), and
[OrdinaryMiddleRealization](../BinomialPowerSums/OrdinaryMiddleRealization.lean).
With $g=(1-2z)^{-1}$ and $\phi=z^2g^3$, Lean proves the formal identity

$$
G_{F_3}(z)=g(z)G_{T_3}(\phi(z)).
$$

The normalized invariant differential on the smooth projective Dixon
curve of parameter $\phi$ has exactly this horizontal period. Its
minimal order-two module occurs in actual degree-one hypercohomology.
[OrdinaryMiddleTorus](../BinomialPowerSums/OrdinaryMiddleTorus.lean)
and [OrdinaryMiddleCompactification](../BinomialPowerSums/OrdinaryMiddleCompactification.lean)
identify the full ordinary torus as a dense open subscheme of that curve.
The endpoint `Franel.DixonPullback.Torus.ordinary_cubic_middle`
combines the compactification, the actual horizontal subquotient and
sharp minimality in degree one. These cubic results do not assume the
general residue, monodromy or differential-Galois assertions.

[MiddleDescentMonodromy](../BinomialPowerSums/MiddleDescentMonodromy.lean)
proves the open monodromy bound in degree zero. Over an algebraically
closed differential extension, a common positive power of the given
$K$-automorphism fixes every scalar solution if the automorphism fixes
the constants.

For general $q=r-2$, `PeriodSubquotient.Connection.Simple.middle_degree_of_residues`
proves that a simple constituent lifts through the residue sequences to a
projective realization in degree $q$, and that no smaller smooth degree
works, under the displayed hypotheses. The proof uses the long monodromy
block to exclude all lower-degree terms in the residue tower. The
period comparison and horizontal first residue on the original torus
complements are now proved in
[TorusSeedResidue](../geometry/BoundaryStrata/TorusSeedResidue.lean).
[TorusAmbientCohomology](../geometry/BoundaryStrata/TorusAmbientCohomology.lean)
now excludes the ambient torus term for every nonscalar simple seed
constituent. The actual projective compactification carrying every
nonscalar simple constituent is now constructed. The general application
now uses seed simplicity to give a single projective realization in
degree $0\le m\le r-2$, positive when $r\ge3$. For $r\ge2$ the least scalar modules occur in degree $r-2$ on the literal
smooth affine hypersurfaces. The [local block and residue obstruction](formalization-derivative-separation-2026-12-15.md)
reduce the remaining assertion about the chosen projective resolutions
and sharp minimality to the positive-degree residue comparison.

## Theorems 1.5 and 12.1. Companion derivatives

### The general upper bound and the four-label basis

[JetOrbitSharp](../BinomialPowerSums/JetOrbitSharp.lean) proves algebraicity of the derivative field over the prescribed jets for every label set. For a finite set, [JetOrbitTotals](../BinomialPowerSums/JetOrbitTotals.lean) bounds each increment and the total. [JetOrbitExact](../BinomialPowerSums/JetOrbitExact.lean) proves that equality of the total implies all the prescribed increments in every ordering that respects the homogeneous indices. [JetOrbitColumnsBasis](../BinomialPowerSums/JetOrbitColumnsBasis.lean) proves exact results for complex linear combinations of homogeneous Taylor solutions under the full image hypothesis for that label.

For $F_3,F_4,F_5,T_3$, [JetExtensionPrescribed](../BinomialPowerSums/JetExtensionPrescribed.lean) proves independence, rational generation and exact increments without an additional hypothesis. [JetExtensionMixtures](../BinomialPowerSums/JetExtensionMixtures.lean) treats sums of representatives from these spaces. [JetExtensionGlobal](../BinomialPowerSums/JetExtensionGlobal.lean) preserves the calculated beginning in a larger enumeration. [JetOrbitDepth](../BinomialPowerSums/JetOrbitDepth.lean) determines the first three jets of $T_4$ as a transcendence basis for its seed field.

[SignedComplete](../BinomialPowerSums/SignedComplete.lean) allows two arbitrary positive signed companions at every distinct exponent. For larger selections one applies the schedule condition below only to exponents carrying at least three positions. [OrdinaryCompleteSpaces](../BinomialPowerSums/OrdinaryCompleteSpaces.lean) gives the five full ordinary spaces through seven. [OrdinaryCompleteSeven](../BinomialPowerSums/OrdinaryCompleteSeven.lean) gives at least 24 independent entries for both signs in this range. [OrdinaryCompleteCross](../BinomialPowerSums/OrdinaryCompleteCross.lean) gives a mixed extension with at most one alternating omission.

### Prescribed rows and simultaneous derivatives

[SignedFreedomSchedule](../BinomialPowerSums/SignedFreedomSchedule.lean) treats finite and infinite choices. At exponent $r$, choose any subset of $1\le j<\lfloor r/2\rfloor$. At each $j\ge2$, at most two exponents may occur both at $j$ and at a larger chosen index. These rows are independent over the entire seed derivative field. In particular, a single positive index per distinct signed exponent has no cardinality, gap or cutoff condition. [SignedFreedomSpaces](../BinomialPowerSums/SignedFreedomSpaces.lean) gives 19 generators for the seven full alternating spaces at $3,\ldots,9$. [SignedFreedomGerms](../BinomialPowerSums/SignedFreedomGerms.lean) gives the corresponding value-field and germ-rank statements.

[SeedMixtureSchedules](../BinomialPowerSums/SeedMixtureSchedules.lean) keeps these schedules together with the seed and first derivative at all odd ordinary exponents, the ordinary quartic and the alternating cubic, and one arbitrary derivative of every remaining seed. Its mixed-sign version uses [SignedFreedomMixed](../BinomialPowerSums/SignedFreedomMixed.lean). The separate [ordinary quotient theorem](../BinomialPowerSums/OrdinarySecondDigitCoordinates.lean) handles a nonconstant rational expression in the normalized ordinary companion series at each distinct exponent.

For arbitrary finite observations that are sums across labels, [SeedMixtureObserved](../BinomialPowerSums/SeedMixtureObserved.lean) recovers every component derivative by affine linear expressions in initial derivatives. Each projected rational germ rank contributes its product with the seed differential order to the linear rank modulo $\mathbb C(z)$. [SeedMixtureThree](../BinomialPowerSums/SeedMixtureThree.lean) gives an exact transcendence basis and relative degrees when the components belong to the Franel, ordinary quartic and Dixon spaces. [SeedMixtureOddSums](../BinomialPowerSums/SeedMixtureOddSums.lean) proves a lower bound of $2N$ independent consecutive derivatives, starting at order zero, for a sum of $N$ distinct seeds from the simultaneous two-jet family.

### Other prescribed mixed families

[PrescribedMixedSpaces](../BinomialPowerSums/PrescribedMixedSpaces.lean)
proves complete solution-space independence for the ordinary cubic and
quartic, any two distinct higher ordinary exponents, the alternating
cubic and quartic, and any two distinct higher alternating exponents.
The result includes arbitrary rational bases, independently chosen
minimal recurrences, and arbitrary rational representatives. For both
signs at exponents three through six there are eighteen independent
canonical generators.

[LastCompanions](../BinomialPowerSums/LastCompanions.lean) proves joint
independence of every last positive companion of both families over all
seed derivatives, and retains every seed value over the rational-function
field. No exponent is omitted. These results follow from the prescribed
mixed tower and the strict convexity argument for every signed triple;
the [mixed-space continuation](formalization-mixed-spaces-2026-12-13.md)
gives the proof and exact scope. The earlier constructions described
below remain available as separate entry points.

### Earlier results on individual indices and six signed exponents

[OrdinaryVariableAllIndices](../BinomialPowerSums/OrdinaryVariableAllIndices.lean)
proves that any injective family of ordinary exponents $r_i\ge5$ admits
independently chosen positive companion indices $j_i$, jointly over all
seed derivatives. The result includes infinite index types by finite
character. Its deformation-row statement permits every $j_i>0$; the
canonical recurrence range is $j_i<\lfloor(r_i+1)/2\rfloor$.

[SignedPrescribedSexticAllIndices](../BinomialPowerSums/SignedPrescribedSexticAllIndices.lean)
proves the signed counterpart for every family of at most six distinct
exponents, with $0<j_i<\lfloor r_i/2\rfloor$. Its exact coefficient
certificate imposes neither an exponent cutoff nor a gap restriction.
Both signs have an endpoint adjoining all seed values over $\mathbb C(z)$.
Each new individual-index family selects one positive row at each
exponent; it does not include every intermediate row at every exponent.

[SignedPrescribedAllIndices](../BinomialPowerSums/SignedPrescribedAllIndices.lean)
also proves a uniform individual-index theorem for every finite
cardinality. One cutoff works for every injective exponent family above
it and every admissible index assignment. The signed sextuple may be
extended by a prescribed finite tail, with individual indices and one
cutoff independent of the full index assignment, in
[SignedPrescribedVariableExtension](../BinomialPowerSums/SignedPrescribedVariableExtension.lean),
or at a common index with the full existing ordinary tower in
[SignedPrescribedSexticMixed](../BinomialPowerSums/SignedPrescribedSexticMixed.lean).
The [continuation report](formalization-companion-bases-2026-12-14.md)
explains the affine and graded recovery arguments and the independent
1,653-term certificate verification.

### Earlier signed quintuples and uniform finite extensions

[SignedPrescribedQuintic](../BinomialPowerSums/SignedPrescribedQuintic.lean)
proves independence of any five alternating companions with prescribed
exponents $4\le r_1<r_2<r_3<r_4<r_5$ at a common index
$0<j<\lfloor r_1/2\rfloor$, over the field generated by all seed
derivatives. Its exact discrete determinant proof has no asymptotic cutoff.

[SignedPrescribedUniform](../BinomialPowerSums/SignedPrescribedUniform.lean)
proves that, for each positive index and fixed finite cardinality, one
cutoff works for every distinct prescribed tuple above it, with no bound
on its gaps. [SignedPrescribedQuinticExtension](../BinomialPowerSums/SignedPrescribedQuinticExtension.lean)
now retains any fixed admissible quintuple while adjoining any prescribed
finite tail above one cutoff, uniformly in all tail choices and gaps.
The five fixed initial exponents need not lie above the cutoff.

[SignedPrescribedQuinticMixed](../BinomialPowerSums/SignedPrescribedQuinticMixed.lean)
retains the quintuple with every admissible ordinary exponent at one
positive index and a prescribed pair of ordinary companions at every
higher index. The complete assertion across every prescribed sign,
exponent, and intermediate index remains open. The signed pair theorem removes the cutoff and cardinality bound for up to two choices per distinct exponent.

### Three ordinary first companions and the larger mixed family

[`Coincident.OrdinaryBlocks.ordinary_triple`](../BinomialPowerSums/CoincidentOrdinaryTriple.lean)
proves algebraic independence of the ordinary first companions at
every $3\le r<s<t$, over the field of all seed derivatives of both
families. Its determinant proof uses a second full-prime block and a
uniform strict convexity inequality.
[`Coincident.MixedTriple.with_all_seeds`](../BinomialPowerSums/CoincidentMixedTriple.lean)
combines them with all seeds, one alternating first companion, and
two companions of each family at every higher index. The
[continuation note](formalization-continuation-2026-12-13.md) gives the
precise scope and the new fifth-power local data. Neither result
asserts arbitrary coincident multiplicity or the general higher
transcendence lengths.


### Unrestricted linear independence and normalized higher derivatives

[CoincidentLinearRelation](../BinomialPowerSums/CoincidentLinearRelation.lean)
and [CoincidentLinearIndependence](../BinomialPowerSums/CoincidentLinearIndependence.lean)
prove joint linear independence over $\mathbb C(z)$ of `1` and every
admissible companion, without any multiplicity bound at a common index.
For a finite linear relation with polynomial coefficients, contraction
at a sufficiently large prime isolates the highest companion index. The remaining relation among
seed series is eliminated by their already-proved simultaneous algebraic
independence. Descending the indices eliminates every coefficient.
[CoincidentRepresentatives](../BinomialPowerSums/CoincidentRepresentatives.lean)
passes this result to arbitrary rational bases of the solution germs,
including arbitrary and independently chosen finite initial segments.
The final declarations include `Coincident.all_with_one`,
`Coincident.all_bases_with_one` and `Coincident.all_minimal_recurrences`.
This is a linear-independence result; it does not replace the missing
algebraic-independence assertion in Theorem 1.5.

For the seed functions $f_\lambda$, put

$$
E_S=\mathbb C(z)\left(\frac{f_\lambda^{(k)}}{f_\lambda}:
  \lambda\in S,\ k\ge0\right),\qquad
D_S=\mathbb C(z)\left(f_\lambda^{(k)}:
  \lambda\in S,\ k\ge0\right).
$$

[HigherJetNormalization](../BinomialPowerSums/HigherJetNormalization.lean)
extends the prime-digit identities to every derivative order.
[HigherJetProjective](../BinomialPowerSums/HigherJetProjective.lean)
uses them to prove that all selected seed values are algebraically
independent over $E_S$.
[HigherJetFields](../BinomialPowerSums/HigherJetFields.lean) proves
$D_S=E_S(f_\lambda:\lambda\in S)$, supplies an explicit rational-function
field equivalence, and proves that the seeds form a transcendence basis
over $E_S$. In particular, for finite $S$,

$$
\operatorname{trdeg}_{\mathbb C(z)}D_S
 =\operatorname{trdeg}_{\mathbb C(z)}E_S+|S|.
$$

The same file proves that $E_S$ is precisely the differential field
generated by the logarithmic derivatives $f'_\lambda/f_\lambda$.
The proof covers infinite selections as well, with cardinal-valued
transcendence degrees. The general value of
$\operatorname{trdeg}_{\mathbb C(z)}E_S$ is not asserted. Consequently,
this field decomposition does not yet identify the higher predicted
lengths in Theorem 12.1.

### Derivative pairs of every seed

[SeedMixturePairs](../BinomialPowerSums/SeedMixturePairs.lean) proves algebraic independence of any two distinct derivatives of either seed at every exponent $r\ge3$. There is no upper bound on the derivative orders. The ratio of the two derivatives is transcendental by Lucas descent and the indicial double root. [SeedGaloisTaylorPairs](../BinomialPowerSums/SeedGaloisTaylorPairs.lean) proves independence of every consecutive pair for any nonzero complex linear combination in the canonical homogeneous Taylor span. [SeedGaloisHomogeneous](../BinomialPowerSums/SeedGaloisHomogeneous.lean) gives the result on the full logarithmic solution space. These proofs extend the following earlier special cases.

[HigherSeedPairs](../BinomialPowerSums/HigherSeedPairs.lean) proves that a
pair of derivatives of either actual seed family at $r\ge3$ is algebraically independent over
$\mathbb C(z)$ if and only if it is linearly independent. The proof
uses [higher Lucas quotients](../BinomialPowerSums/HigherJetRatioRational.lean):
an algebraic quotient of two derivatives is rational. Thus distinct
orders below the least differential order give independent pairs.

[FifthDerivativePairs](../BinomialPowerSums/FifthDerivativePairs.lean)
proves independence of every two distinct derivatives of the actual
ordinary fifth-power seed, including arbitrarily high orders. Its first
logarithmic solution excludes a rational ratio by comparing leading poles.
Every four consecutive derivatives, at any starting order, also form a
linear basis of the actual derivative module and generate its full
derivative field.
[FifthDerivativeTranscendenceBasis](../BinomialPowerSums/FifthDerivativeTranscendenceBasis.lean)
now proves that every such quartet is algebraically independent, hence
a transcendence basis. The exact transcendence degree of this single-seed
field over $\mathbb C(z)$ is four. Each quartet gives a rational-function
field presentation. This does not yet compute successive relative degrees
over fields generated by all derivatives of other seeds.
[FifthDerivativeMixed](../BinomialPowerSums/FifthDerivativeMixed.lean)
retains any one shifted quartet jointly with one arbitrary derivative of
every other seed and every last positive companion of both signs.

### Complete ordinary fifth-power companion basis

[FifthCompanionTranscendenceBasis](../BinomialPowerSums/FifthCompanionTranscendenceBasis.lean)
proves the full singleton case of Theorem 12.1 for all three canonical
ordinary fifth-power companions $G_j=A_{5,j}$, $0\le j\le2$:

$$
K\bigl(G_j^{(k)}:0\le j\le2,\ k\ge0\bigr)
 =K\bigl(G_j^{(k)}:0\le j\le2,\ 0\le k\le3\bigr),
\qquad K=\mathbb C(z).
$$

The twelve displayed generators are algebraically independent. The file
constructs a rational-function field equivalence, proves exact
transcendence degree twelve, and proves that each companion contributes
four to the successive relative degree for every injective companion
ordering. It also gives the manuscript's prescribed initial-tuple and
`Increments` statements directly.

[FifthCompanionRepresentativeJets](../BinomialPowerSums/FifthCompanionRepresentativeJets.lean)
transfers the twelve-jet basis and rational generation to every rational
basis of every minimal fifth-power recurrence and to all rational
representatives of its germs, including arbitrary finite-prefix changes.
The generic bounded-jet transfer is in
[CompanionJetBasisChange](../BinomialPowerSums/CompanionJetBasisChange.lean).

The proof constructs the actual augmented differential field, lifts
homogeneous automorphisms, and proves independence of all eight positive
companion jets over the homogeneous solution field. The existing seed
quartet supplies four further coordinates over $K$. The
[continuation report](formalization-companion-bases-2026-12-14.md#the-full-ordinary-fifth-power-companion-field)
gives the translation-space and nonsplitting argument. Independence of
these complete fields across arbitrary other exponents remains a separate
unfinished assertion.

### Comparing the actual fifth-power fundamental fields

[FifthSolutionRingComparison](../BinomialPowerSums/FifthSolutionRingComparison.lean)
identifies the generated origin and conifold fundamental fields by a
differential $\mathbb C(z)$-isomorphism. It identifies the conifold
solution-ring fraction field with the published origin `Extension`;
neither entire ambient Laurent-logarithm field is asserted to be that
generated field. The proof specializes horizontal transition matrices
after coefficientwise differential-ideal descent and upgrades mutual
surjections using the Noetherian property.

[FifthOriginTranslations](../BinomialPowerSums/FifthOriginTranslations.lean)
constructs a faithful additive group of arbitrary constant logarithm
translations on the actual origin field.
[FifthConifoldTransport](../BinomialPowerSums/FifthConifoldTransport.lean)
transports the conifold turn to the same field and retains its nonzero
rank-one, square-zero variation on a complete horizontal system. The
chosen comparison is not an explicit computed connection matrix.
[FifthGaloisFixedField](../BinomialPowerSums/FifthGaloisFixedField.lean)
now proves that the common fixed field of the actual differential
automorphisms is exactly $\mathbb C(z)$ and that the generated solution
ring is differentially simple. Fixed-field descent gives irreducibility
of the constant representation.
[FifthConifoldTranslations](../BinomialPowerSums/FifthConifoldTranslations.lean)
transports every conifold logarithm translation to an actual automorphism.
[FifthFullGalois](../BinomialPowerSums/FifthFullGalois.lean) then proves
`fullSymplecticImage` without an additional mathematical hypothesis and
constructs a group isomorphism with the full isometry group of the
certified nondegenerate alternating form. Its theorem `four_seed_jets`
proves unconditional joint independence of the first four actual seed
derivatives. The [Galois-descent report](formalization-galois-descent-2026-12-14.md)
gives the proof route and distinguishes this single-seed result from the
remaining all-exponent relative transcendence degree problem.

### Full quartic and augmented fifth-power Galois groups

[QuarticFullGalois](../BinomialPowerSums/QuarticFullGalois.lean) constructs
`QuarticSolutionField.differentialGaloisEquiv`, an isomorphism from the actual
quartic differential automorphism group to the full complex orthogonal group
in dimension three. The fixed-field theorem, irreducibility, the complete
origin-translation family, elementary root-group generation, and the
nontrivial determinant character are all proved for the actual solution field.

[FifthCompanionFullGalois](../BinomialPowerSums/FifthCompanionFullGalois.lean)
constructs `FifthCompanionGalois.differentialGaloisEquiv` for the actual
augmented field containing the complete homogeneous system and both
particular companion columns. Its group is
$(\mathbb C^4\times\mathbb C^4)\rtimes\operatorname{Sp}_4(\mathbb C)$,
with every prescribed pair of translation vectors and every homogeneous
symplectic action realized. The augmented field and the twelve-coordinate
analytic derivative field above are distinct constructions.

### Fifth-power differential orders

[FifthExplicitRecurrence](../BinomialPowerSums/FifthExplicitRecurrence.lean)
and [FifthCompanionOrder](../BinomialPowerSums/FifthCompanionOrder.lean)
complete the homogeneous differential-order table for the ordinary
fifth-power family: the canonical indices $j=0,1,2$ have exact orders
$4,5,5$, respectively, over both $\mathbb Q(z)$ and $\mathbb C(z)$.
The proof certifies an explicit Euler operator by a polynomial identity,
uses its first row to separate the first positive companion, and applies
the actual rational-output comparison.

More generally, a rational representative of a nonzero fifth-power
recurrence germ has order four exactly when its full generating series
is a scalar multiple of the seed, and order five otherwise. This
includes arbitrary finite changes to initial coefficients. These are
linear differential-order statements. The [mixed-field continuation](formalization-mixed-fields-2026-12-14.md#fifth-power-fields-of-arbitrary-rational-solution-families)
now proves the complete derivative-field statement for arbitrary finite
rational fifth-power solution families. Prescribed derivative bases for
general higher-exponent collections in Theorem 12.1 remain unformalized.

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

### All seed values, and collisions of companion indices

[LucasFamilySeeds](../BinomialPowerSums/LucasFamilySeeds.lean) proves
`LucasRelations.seeds_independent` over $\mathbb C(z)$ for the entire
infinite family of seeds of both types. The finite argument reduces a
dependence to a rational quotient of distinct monomials by
[Lucas descent](../BinomialPowerSums/LucasFamily.lean). Cancel common
factors and take the smallest positive radius among the remaining
factors. It occurs on one side only. On this side the product grows at
most as a power of a logarithm. On the other side the product converges
beyond that radius. Thus both polynomials in a cleared relation must
vanish at the radius, and descent excludes the relation. See
[the alternating coefficient bound](../BinomialPowerSums/SeedSliceBound.lean),
[boundary argument](../BinomialPowerSums/LucasFamilySeparation.lean) and
[monomial comparison](../BinomialPowerSums/LucasFamilyMonomials.lean).

Write $E$ for the field generated over $\mathbb C(z)$ by all derivatives
of all seeds. Two results separate rows with the same exceptional index.

* **Ordinary rows.** At every positive index $j$, choose two distinct
  exponents at least three. The pair may change with $j$.
  [SharedPrimeTower](../BinomialPowerSums/SharedPrimeTower.lean) proves
  independence of all these rows together over $E$. Cancel the leading
  residues by multiplying each row by the other seed and a scalar.
  [The adjacent-row calculation](../BinomialPowerSums/SharedPrimeAdjacent.lean)
  detects a denominator of exponent $2j-1$ at $p$ or $p+1$, while the
  original row reaches exponent $2j$. One may also include one alternating
  row at each admissible positive index, as proved in
  [SharedPrimeMixed](../BinomialPowerSums/SharedPrimeMixed.lean).
  Consequently `LucasRelations.four_minimal_recurrences` in
  [LucasFamilySpacesFour](../BinomialPowerSums/LucasFamilySpacesFour.lean)
  allows arbitrary bases and finite prefixes for any two distinct ordinary
  exponents together with the alternating cubic and one alternating exponent
  above three.
* **Alternating rows.** At $j=1$ any two distinct exponents at least four
  work over $E$. Set $m=(p-1)/2$ and $w=(-1)^{(p+1)/2}p$. The eventual
  residues of $w^k[x^{km+n}]U$ modulo $p$ for $k=1,2$ and fixed $n$
  define series $D_1 U,D_2 U$. The [Cauchy product](../BinomialPowerSums/HalfProduct.lean)
  has a cross term at $k=2$. Consequently $D_1$ and $2D_2-D_1^2$ both
  obey the Leibniz rule where defined. The
  [Jacobian criterion](../BinomialPowerSums/HalfJacobian.lean) uses a
  rational-linear projection retaining a nonzero partial derivative
  of a hypothetical simple relation. The determinant is nonzero by the
  [odd-row comparison](../BinomialPowerSums/HalfOdd.lean) and the
  [coefficient calculation](../BinomialPowerSums/HalfOddCoefficient.lean).
  See `HalfBlocks.alternating_pair` in
  [HalfIndependence](../BinomialPowerSums/HalfIndependence.lean).
  [LucasFamilyAlternating](../BinomialPowerSums/LucasFamilyAlternating.lean)
  adds all seeds and any higher alternating rows at distinct indices.

  The extension to pairs at **every** positive alternating index uses
  a different calculation for $j\ge2$. At $n=(p+1)/2$, write $U_{s,j}$
  for the alternating companion of exponent $s+1$, $H_s$ for the odd
  deformation, and $a_{s,j}$ for `HalfBlocks.amp s j`. For all sufficiently
  large primes [HalfSlope](../BinomialPowerSums/HalfSlope.lean) proves

  $$
  p^{2j-1}[z^n]U_{s,j}\equiv
  (-1)^n a_{s,j} H_s(0)(1+sp/2)\pmod{p^2}.
  $$

  In $a_{t,j}U_{s,j}H_t-a_{s,j}U_{t,j}H_s$ the leading residues cancel.
  [HalfPairDrop](../BinomialPowerSums/HalfPairDrop.lean) controls all
  fixed offsets, and [HalfPairPeak](../BinomialPowerSums/HalfPairPeak.lean)
  uses the difference $s-t$ to detect the exact denominator exponent
  $2j-2$. The original companion reaches $2j-1$. The two successive
  steps give `HalfBlocks.higher_pair` over the field of seed derivatives
  and earlier rows. [HalfTower](../BinomialPowerSums/HalfTower.lean)
  assembles these pairs at distinct positive indices. Each pair may
  be chosen independently, subject to the recurrence widths. In
  particular `HalfBlocks.three_minimal` treats arbitrary rational
  solution bases and representatives for the three alternating labels
  $3,r,t$ with $4\le r<t$.

The two conclusions have different base fields at the first alternating
index. The proof for a pair at $j=1$ works over $E$, whereas the proof
for a single alternating row also allows all ordinary jets in the base.
This distinction affects only the first alternating index.

[MixedPairs](../BinomialPowerSums/MixedPairs.lean) combines the arguments.
`MixedPairs.with_all_seeds` gives simultaneous independence of all seeds,
two ordinary values at each $j\ge1$, one alternating value at $j=1$,
and two alternating values at each $j\ge2$. The exponents may vary
with $j$, subject to the widths and distinctness within each pair.
The proof first adjoins the ordinary rows, then the first alternating
row, then the higher alternating pairs in order.

For a concrete choice, at each $j\ge2$ use the following exponents.

| Family | Exponents with last index $j$ |
| --- | --- |
| Ordinary | $2j+1,2j+2$ |
| Alternating | $2j+2,2j+3$ |

At $j=1$ take $F_3,F_4$ and one of $T_4,T_5$. Then
`MixedPairs.last_with_seeds` includes every seed together with every
last positive companion except that of the omitted alternating label.
The new `Coincident.LastCompanions.with_all_seeds` removes that omission.
Alternatively, `MixedPairs.last_with_eleven_jets` starts with the eleven
entries displayed below in place of all seeds and the two first ordinary
companions. The last positive companions alone do not exhaust the rows
once the recurrence width exceeds two.

### Two initial jets at every index

Fix **one** label of width $w$. The $2w$ series $G_i,G_i'$ are
algebraically independent, even after adjoining every other seed value.
This applies to arbitrary rational representatives of a rational basis.
[HalfCombined](../BinomialPowerSums/HalfCombined.lean) gives
`CompanionJets.minimal_recurrence_pairs_and_other_seeds` and
`singleton_enumerated_bounds`. In particular every actual length in the
singleton enumeration is at least two, and the total transcendence
degree is at least $2w$.

For $j>0$ in the ordinary family, first divide the companion by its seed.
Applying the Euler derivative to this quotient loses exactly one
denominator power at $p$. See
[OrdinaryJetPeak](../BinomialPowerSums/OrdinaryJetPeak.lean).
At the first positive alternating index the two-block determinant also
separates a series and its Euler derivative, as shown in
[HalfJetPair](../BinomialPowerSums/HalfJetPair.lean). At $j\ge2$ write
$H$ for the odd deformation and $\theta=z\,d/dz$. The series

$$
((2\theta-1)U)H-2U\theta H
$$

has denominator exponent $2j-2$ at $(p+1)/2$, one below that of $U$.
The leading residue of $U$ is proportional to a translate of $H$, so
[the cancellation](../BinomialPowerSums/HalfCancellation.lean) persists
at each fixed offset. [HalfHigher](../BinomialPowerSums/HalfHigher.lean)
adjoins $H,H'$ temporarily, then descends independence to the field of
all seed derivatives and all earlier stages.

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

### Exact joint basis for the two cubics and the ordinary quartic

Write $f_r,t_r$ for the ordinary and alternating seeds and $u_r$ for
the first positive ordinary companion. The following eleven functions
are algebraically independent over $\mathbb C(z)$ and generate the field
of all derivatives of these five rows.

$$
 f_3,f_3',\quad u_3,u_3',\quad
 f_4,f_4',\quad u_4,u_4',u_4'',\quad t_3,t_3'.
$$

[TripleTheorem](../BinomialPowerSums/TripleTheorem.lean) exposes the
results in `QuarticJet.Triple`. In `relative_lengths` the set of labels
may be any subset of these three labels, and the row numbering is any
injection into the natural numbers. Every increment equals its prescribed
length. The joint degrees for the pairs of labels are therefore $9$,
$6$ and $7$ for $(F_3,F_4)$, $(F_3,T_3)$ and $(F_4,T_3)$ respectively.

1. [Cartier extraction](../BinomialPowerSums/SeedLogAll.lean) reduces
   adjoining selected first derivatives to the independence of the
   corresponding logarithmic derivatives. [QuarticJetLogAll](../BinomialPowerSums/QuarticJetLogAll.lean)
   adds $f_3',f_4',t_3'$ to the entire family of seed values. The
   normalized Franel Wronskian $W$, with $W'=f_3$, is transcendental
   over the field of all seed derivatives. Its denominator exponent
   at $p$ is one, leaving room for $u_4$ with exponent two.
2. Put $f=f_4$, $g=u_4$, $\delta=z\partial$. The [quartic equation](../BinomialPowerSums/QuarticJetConnection.lean)
   has a polarized quadratic form $M$ with $M(f,f)=0$. Use
   $t=\delta f/f$, $j=M(f,g)$, $v=\delta g-tg$, $h=g/f$.
   [RelativeQuarticExtend](../BinomialPowerSums/RelativeQuarticExtend.lean)
   proves independence of $f,t,j,v,h$ over the field of the four cubic
   seed coordinates and $W$, by partial differentiation and Laurent
   coefficient obstructions.
3. [TripleStability](../BinomialPowerSums/TripleStability.lean) shows
   that omitting $W$ from these ten coordinates leaves a differential
   field. A partial derivative with respect to $W$ would turn an
   algebraic dependence of $u_3$ into an impossible Laurent primitive.
   [CubicLast](../BinomialPowerSums/CubicLast.lean) proves this obstruction.
   [TripleIndependence](../BinomialPowerSums/TripleIndependence.lean)
   gives eleven independent auxiliary coordinates.
4. The [first integral and equations](../BinomialPowerSums/QuarticJetGeneration.lean)
   express all higher derivatives in the field of the displayed jets.
   The independent coordinates give the matching lower bound.
   [TripleBasisSubsets](../BinomialPowerSums/TripleBasisSubsets.lean)
   restricts to each subcollection. Since the individual upper bounds
   add up to the actual total, each bound is attained.

### What persists in the full enumeration

The canonical enumeration pairs the label number and the companion index.
[TriplePrefix](../BinomialPowerSums/TriplePrefix.lean) proves that the
five rows of the two cubics and the ordinary quartic are exactly the
ones with code below nine. Hence `QuarticJet.Triple.prefix_lengths`
identifies their actual increments even in the basis of the full
infinite family. This also works upon restricting the enumeration to
an arbitrary subset of labels.

For an even alternating exponent $r=2(j+1)\ge4$, no alternating row
of index $j$ or higher occurs earlier than its last row. All ordinary
predecessors have lower scale. [EvenAlternatingDepth](../BinomialPowerSums/EvenAlternatingDepth.lean)
therefore proves a positive relative degree for this last row, and
a relative degree at least two when $r\ge6$. These bounds hold in the
same full enumeration. They do not determine the exact higher lengths.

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
lies between $2w$ and $wd$.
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
A single jointly independent selection now contains infinitely many
companions at every positive index in both families simultaneously,
over all seed derivatives. The exponents are selected and lie in the
canonical recurrence ranges. The new
[ordinary prescribed theorem](../BinomialPowerSums/OrdinaryPrescribedComplete.lean)
removes exponent selection at each fixed positive ordinary index: it
includes every admissible exponent, including $3,4$ at index one.
[Cofinite extension](../BinomialPowerSums/CoincidentSignedCofinite.lean)
also holds for both signs after adjoining any finite independent family.
The fully prescribed simultaneous statement across all signs and indices
remains unproved.

[JetOrbitExact](../BinomialPowerSums/JetOrbitExact.lean) identifies the missing input with a lower bound on the total transcendence degree. In its earlier formulation, `CompanionJets.DegreeSteps` says that, for every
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
These lemmas have explicit representation-theoretic hypotheses. A monodromy approach to the remaining lower bound would require a uniform calculation of the actual joint image and its translations.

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
