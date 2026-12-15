import BinomialPowerSums.GeometricObstructionTransfer
import BinomialPowerSums.ProjectiveConnectionFiltration
import BinomialPowerSums.MiddleDescentOrder

/-! # The remaining geometric comparison for sharp seed degree

Only positive smaller degrees require a comparison. A normalized residue
bound at exponent zero suffices, so ramified factors need no solutions
in the unramified logarithmic field used for the seed block.
-/

namespace BinomialPowerSums.GeometricObstruction

open PeriodSubquotient DifferentialBound DifferentialEquation HarmonicPeriods
open AlgebraicGeometry CategoryTheory RelativePeriodAlgebra ParameterCotangent
open scoped RatFunc PowerSeries
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The local geometric input, independent of the binomial sums. -/
def PositiveResidueBoundBelow (q : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of K)) [Smooth p]
    [IsSeparated p] [QuasiCompact p],
    ∃ b ≤ j+1, ResidueBound (gaussManinConnection p j) b

/-- At exponents two and three the comparison has empty range. -/
theorem positiveResidueBoundBelow_small {q : ℕ} (hq : q ≤ 1) :
    PositiveResidueBoundBelow q := by
  intro j hj hjq
  omega

/-- Any projective upper bound is sharp under the local comparison. -/
theorem seed_sharp_of_residue_bound {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    (hp : ProjectiveDegreeAtMost (r-2) (scalarOperatorConnection (differentialCoefficients M)))
    (hb : PositiveResidueBoundBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) := by
  have lower (j : ℕ) (hj : SmoothDegree j
      (scalarOperatorConnection (differentialCoefficients M))) : r-2 ≤ j := by
    by_contra! hlt
    have hpos := MiddleDescent.positive_degree (r := r) (by omega) hu hμ hM hl hj
    obtain ⟨X,p,hs,hsep,hqc,hsub⟩ := hj
    obtain ⟨b,hb',hres⟩ := hb j hpos hlt X p
    have hsize : r-1 ≤ b := by
      rcases Set.mem_insert_iff.mp hu with rfl | h
      · exact ordinary_residue_lower_bound hr hres hM hsub
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact alternating_residue_lower_bound hr hres hM hsub
    omega
  obtain ⟨m,hm,hreal⟩ := hp.projective
  have heq := le_antisymm hm (lower m hreal.smooth)
  subst m
  exact ⟨hreal,hreal.smooth,fun j hj => lower j hj⟩

end
end BinomialPowerSums.GeometricObstruction
