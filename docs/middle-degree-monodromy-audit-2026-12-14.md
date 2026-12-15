# Historical monodromy criterion for Proposition 11.3

**Update.** The [arithmetic proof](projective-curvature.md) establishes Proposition 11.3 for both signs and every $r\ge2$. The discussion below records a different route via analytic monodromy. The original quartic and fifth-power bounds have since been sharpened to degrees two and three.

## Reduction to positive projective degrees

[Projective descent](../geometry/BoundaryStrata/ProjectiveDescent.lean) now shows that the least smooth and projective degrees of a simple connection coincide. It uses a horizontal Mayer–Vietoris sequence, integral standard smooth charts and the resolution of their boundaries. The [earlier comparison](formalization-joint-images-2026-12-15.md#proposition-113) reduces the lower bound to a curvature estimate for smooth projective cohomology. The [cochain calculation](../BinomialPowerSums/ComparisonProjectiveReduction.lean) proves divisibility without assuming that cohomology commutes with reduction. The [integral construction](projective-curvature.md) now proves the requisite curvature bound. The alternative local residue and solution-field conditions below are separate questions.

## 15 December 2026 update on both seed families

[Seed simplicity](../BinomialPowerSums/SeedPropagationSeeds.lean) now
holds over $\mathbb Q(z)$ for every $r\ge2$, with
[irreducibility over $\mathbb C(z)$](../BinomialPowerSums/ComplexSeedSimple.lean).
[Formal monodromy](../BinomialPowerSums/GeometricObstructionLongBlock.lean)
gives a length-$r-1$ block on each actual scalar quotient. The alternating
construction descends to the original variable.

The [residue argument](../BinomialPowerSums/GeometricObstruction.lean)
provides another way to transfer a degree bound through subquotients.
It requires no common solution field for the ambient connections.
In particular, the logarithmic field used for the seed need not
contain fractional powers of the parameter for ramified ambient solutions.

For a degree-$j$ Gauss–Manin connection with $0<j<r-2$, the alternative
geometric input in [SeedSharpMiddle](../BinomialPowerSums/SeedSharpMiddle.lean)
is a bounded absorbing set with residue polynomial
$T^b\prod_i (T-a_i)$, where $b\le j+1$ and the $a_i$ are nonintegral
rational numbers. [Transfer](../BinomialPowerSums/GeometricObstructionTransfer.lean)
would force $r-1\le b$, a contradiction. The comparison involves
the actual rational connection at the origin. The classical numerical
monodromy estimate alone does not construct this set in Lean.

[SeedProjectiveFiltration](../geometry/BoundaryStrata/SeedProjectiveFiltration.lean)
gives the affine realization and the single projective upper bound
unconditionally. With the indicated comparison it gives the specified
projective resolutions and the lower bound. For $r=2,3$ the comparison
is vacuous. See the [full report](formalization-derivative-separation-2026-12-15.md)
for the theorem names.

## The cited theorem has the required bound

The primary source is Nicholas M. Katz, *Nilpotent connections and the
monodromy theorem: applications of a result of Turrittin*, Publications
Mathématiques de l'IHÉS **39** (1970), 175–232,
[DOI 10.1007/BF02684688](https://doi.org/10.1007/BF02684688).
Theorem 14.3 appears on printed pages 230–231 of the
[author's scan](https://web.math.princeton.edu/~nmk/old/nilpconn.pdf)
(PDF pages 57–58, counted from one).

For a smooth variety over a complex curve's function field, it bounds
local-monodromy nilpotence in degree $q$ by the number of nonzero groups

$$
H^b\bigl(X,\Omega^a_{X/L}(\log D)\bigr),\qquad a+b=q,
$$

on a smooth proper compactification after finite base change. There are
at most $q+1$ such pairs. The theorem includes open varieties; Theorem
14.1 treats the proper case.

This gives the numerical bound used in the manuscript. Formalizing the
full open local monodromy theorem and comparing it with the local solution
field would go beyond the arithmetic argument for Proposition 11.3.

## Earlier formal ingredients

| Ingredient | Existing formal result |
| --- | --- |
| A long block survives positive ramification | `PeriodSubquotient.variation_power_top_ne_zero` in [MiddleConstituent.lean](../BinomialPowerSums/MiddleConstituent.lean) |
| A bound passes to horizontal subquotients when the ambient connection has full solutions | `Connection.MonodromyBound.subquotient` in the same file |
| A long block excludes smaller smooth degrees once the local bound is supplied | `Connection.HasLongBlock.minimal_degree` in the same file |
| Transport to a common compatible differential solution field | `Connection.HasLongBlock.map` in [LocalBlockTransport.lean](../BinomialPowerSums/LocalBlockTransport.lean) |
| The open local bound in degree zero | `MiddleDescent.degree_zero_monodromy` in [MiddleDescentMonodromy.lean](../BinomialPowerSums/MiddleDescentMonodromy.lean) |
| The actual quartic block of length three | `QuarticJet.Frobenius.quartic_long_block` in [QuarticMonodromy.lean](../BinomialPowerSums/QuarticMonodromy.lean) |
| The actual fifth-power block of length four | `FifthFrobenius.fifth_long_block` in [FifthFrobeniusBlock.lean](../BinomialPowerSums/FifthFrobeniusBlock.lean) |
| Simplicity of these two actual minimal modules | [QuarticSimple.lean](../BinomialPowerSums/QuarticSimple.lean) and [FifthSimple.lean](../BinomialPowerSums/FifthSimple.lean) |
| The constituent occurs on the actual ambient compactification or a lower-degree boundary intersection | `DivisorialLog.simple_log_constituent_nonnegative` in [DivisorialMiddleDegree.lean](../BinomialPowerSums/DivisorialMiddleDegree.lean) |
| Projectivity and a finite projective-space embedding of the chosen compactification | `ClosureResolution.resolved_projective` and `resolved_projective_embedding` in [TorusProjectiveDegree.lean](../geometry/BoundaryStrata/TorusProjectiveDegree.lean) |

## Earlier formal residue comparison on 15 December

The new
[`FormalNilpotentGauge`](../BinomialPowerSums/FormalNilpotentGauge.lean)
constructs the normalized gauge for every rational-algebra-valued power
series system with nilpotent residue. The complete formal solution
classification in $R[L][[x]]$ is proved in
[`FormalNilpotentSolutions`](../BinomialPowerSums/FormalNilpotentSolutions.lean).
For logarithm translation $\tau:L\mapsto L+1$, the endpoint
`FormalNilpotentFundamental.iterate_variation_eq_zero_iff` in
[`FormalNilpotentMonodromy`](../BinomialPowerSums/FormalNilpotentMonodromy.lean)
identifies every kernel of $(\tau-1)^q$ with the kernel of the
corresponding residue power on initial data. The invariant solutions
are exactly the Taylor solutions, as proved in
[`FormalNilpotentTaylor`](../BinomialPowerSums/FormalNilpotentTaylor.lean).

Thus a full formal nilpotent-residue model and its exact variation bounds
are available without assuming a spanning system. A geometric proof must
still put the relevant Gauss–Manin connection in that setting, establish
its cohomological nilpotence bound, and identify the formal translation
with the compatible geometric local action. The new algebraic comparison
does not supply those geometric statements by itself.

At this stage the quartic case still required exclusion of degree one,
and the fifth-power case required exclusion of degrees one and two.
At every exponent the bounded finite
projective-filtration statement is unconditional, by
[`ProjectiveConnectionFiltration`](../BinomialPowerSums/ProjectiveConnectionFiltration.lean).
The update above records the subsequent construction of the full local
block on each actual minimal seed module.

## Why the existing residue filtration does not discharge the input

The finite filtration in `DivisorialMiddleDegree.lean` is a logarithmic
**residue-weight filtration**. It identifies its successive contributions
with lower-degree cohomology of actual boundary intersections and tracks
their Gauss–Manin connections. This proves the constituent alternative
used in the compactification argument.

It is not, by definition, a filtration of a local solution space on which
monodromy minus the identity lowers the filtration by one. An arbitrary
extension of modules with bounded nilpotent operators can increase the
nilpotence length. A proof cannot infer the sharp \(q+1\) bound merely
from the existence of the residue filtration or from regular singularity.
The extra geometric structure in the local monodromy theorem must be
formalized.

There is also a field-comparison requirement. The predicate
`OpenMonodromyBelow σ q` quantifies over every relevant Gauss–Manin
connection, asks for a full scalar solution system in one differential
field, and bounds the action of one fixed automorphism `σ`. In the local
block calculations, `σ` is translation of the formal logarithm. It is not
legitimate to apply an analytic local-monodromy theorem to an arbitrary
differential-field automorphism without proving their compatibility.
`LocalBlockTransport.lean` supplies transport after this compatibility is
given, but does not construct the common field or the lift.

## The two applications of the monodromy bound

**Realization on the original compactification.** To rule out the
boundary alternative, it is enough to prove the appropriate bound for
the particular smooth proper boundary strata in the constructed
resolution. The proper theorem can therefore suffice for this part.
`simple_in_ambient_of_boundary_exclusion` then retains the actual chosen
compactification.

**Minimality among all smooth varieties.** The direct monodromy approach to excluding every smaller smooth degree applies the open theorem to arbitrary candidates. This is the `OpenMonodromyBelow` input used by `minimal_degree`. The arithmetic proof first passes to projective constituents, which makes the projective bound sufficient for both applications.

The solution-field route would require a local solution-field model,
the geometric nilpotence bound, and horizontal comparison with the
existing Katz–Oda connections. One route follows Katz's arithmetic
proof through characteristic-positive differential forms, the conjugate
filtration and global nilpotence. A different route would use a
semistable degeneration and its monodromy filtration. The resolution of
the **generic-fibre boundary** currently in the repository does not by
itself construct such a degeneration over a parameter disk.

The [subsequent theorem](../geometry/BoundaryStrata/SeedSharpProjective.lean) proves the quartic and fifth-power cases, along with every higher exponent, by projective descent and Euler curvature.
