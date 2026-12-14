# The remaining monodromy input for Proposition 11.3

This audit concerns the sharp cohomological degree in Proposition 11.3. It
does not add an assumed geometric theorem to the Lean development. The
current unconditional bounds remain degree one or two for the ordinary
quartic and degree one, two or three for the ordinary fifth-power seed.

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

The manuscript's numerical bound is therefore appropriate. Its formal
proof and compatibility with the actual local solution field remain
to be established.

## What the existing Lean statements already provide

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

## Update of 15 December: complete formal residue comparison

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

For the quartic, degree zero is already excluded, so the first additional
geometric obstruction needed is degree one. For the fifth-power seed,
degrees one and two remain. At every exponent the bounded finite
projective-filtration statement is unconditional, by
[`ProjectiveConnectionFiltration`](../BinomialPowerSums/ProjectiveConnectionFiltration.lean).
The sharper constituent arguments still distinguish simple and nonscalar
modules, and the full local block must be connected to the actual minimal
seed module.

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

## Two separate completion targets

**Realization on the original compactification.** To rule out the
boundary alternative, it is enough to prove the appropriate bound for
the particular smooth proper boundary strata in the constructed
resolution. The proper theorem can therefore suffice for this part.
`simple_in_ambient_of_boundary_exclusion` then retains the actual chosen
compactification, rather than replacing it by an unrelated realizing
variety.

**Minimality among all smooth varieties.** To prove that no smaller
smooth cohomological degree can realize the seed, the open theorem is
needed for arbitrary candidate varieties. This is the stronger
`OpenMonodromyBelow` input used by `minimal_degree`.

A viable formal development must supply a local solution-field model,
the geometric nilpotence bound, and horizontal comparison with the
existing Katz–Oda connections. One route follows Katz's arithmetic
proof through characteristic-positive differential forms, the conjugate
filtration and global nilpotence. A different route would use a
semistable degeneration and its monodromy filtration. The resolution of
the **generic-fibre boundary** currently in the repository does not by
itself construct such a degeneration over a parameter disk.

No unconditional sharp-degree claim for the quartic or fifth-power seed
is made by this audit.
