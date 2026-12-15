import BoundaryStrata.SeedSharpProjective
import BinomialPowerSums.KatzProjectiveNilpotence

/-!
# Exact Euler curvature index of both minimal seed equations

Every simple constituent of smooth degree j comes from projective
cohomology in some degree at most j. Hence the integral estimate of
exponent j+1 applies to that constituent. For either seed, the lower
obstruction makes the nilpotence index exact at all sufficiently large
primes in a fixed free model over a finite type order in ℚ(z).
-/

namespace BinomialPowerSums

open PeriodSubquotient RelativePeriodAlgebra DifferentialBound
open DifferentialEquation HarmonicPeriods
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

/-- The bound for simple horizontal subquotients of the cohomology of
a smooth separated quasi-compact scheme, including nonproper schemes. -/
theorem Katz.smooth_simple_nilpotence {V : Type} [AddCommGroup V] [Module K V]
    {D : Connection K V} {j : ℕ} (hD : D.Simple) (hd : SmoothDegree j D) :
    Katz.NilpotentOfOrder D (j+1) := by
  obtain ⟨m,hm,hp⟩ := AffineComparison.projective_descent hD hd
  obtain ⟨_,_,_,hM⟩ := Katz.projective_lattice hp
  exact (hM.mono hm).nilpotence

/-- In degree r−2 the upper estimate is optimal on each seed module.
Here the order of the operator is minimal and its leading coefficient
can be any nonzero rational function. -/
theorem TorusProjectiveDegree.seed_exact_curvature {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    Katz.ExactIndex (scalarOperatorConnection (differentialCoefficients M)) (r-1) := by
  have hp := (TorusProjectiveDegree.seed_least_degrees hr hu hμ hM hl).2.1
  exact Katz.sharp_of_seed hr hu hμ hM hl hp (Connection.IsSubquotientOf.refl _)

end
end BinomialPowerSums
