import BinomialPowerSums.SignedPrescribedSeptic
import BinomialPowerSums.SignedPrescribedAllIndices

/-! # Seven prescribed alternating exponents with individual indices

The exact seven-coordinate certificate supplies independent odd harmonic
velocities.  The first-index parabolic argument and the increasing-weight
recovery then allow every exponent to have its own admissible positive
companion index.  The cardinality bound imposes no restriction on gaps or
ordering of the prescribed exponents.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local instance septicVariableSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance septicVariableSeedBaseTower :
    IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- Every family of at most seven distinct alternating exponents admits
individually chosen positive companion indices, without an exponent cutoff. -/
theorem actual_prescribed_at_most_seven_variable_indices {n : ℕ} (hn : n ≤ 7)
    (e : Fin n → ℕ) (he : Function.Injective e)
    (j : Fin n → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
  have hmin (i : Fin n) : 4 ≤ e i := by
    have := hj i
    have := hje i
    omega
  have hm : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hmin i
    have hk := hmin k
    change e i-1=e k-1 at hik
    omega
  have hb : AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (halfReduced (e i-1))) :=
    OddDigitLaw.independent_of_linearIndependent _
      (fun i ↦ half_reduced_law (e i-1))
      (reduced_at_most_seven hn (fun i ↦ e i-1) hm
        (fun i ↦ by have := hmin i; omega))
  have h := variable_companions_of_reduced (fun i ↦ e i-1) j
    (fun i ↦ by have := hmin i; omega) hj
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)]
        using hje i) hb
  convert h using 1
  funext i
  simp only [HalfBlocks.row,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)]

/-- The exact septuple endpoint, with each index prescribed separately. -/
theorem actual_septuple_variable_indices
    (e : Fin 7 → ℕ) (he : StrictMono e)
    (j : Fin 7 → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (alternatingCompanion (e i) (j i))) :=
  actual_prescribed_at_most_seven_variable_indices (by decide) e he.injective j hj hje

/-- Every ordinary and alternating seed value remains jointly independent
with the complete prescribed family of at most seven variable-index companions. -/
theorem actual_prescribed_at_most_seven_variable_indices_with_seeds
    {n : ℕ} (hn : n ≤ 7) (e : Fin n → ℕ) (he : Function.Injective e)
    (j : Fin n → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (actual_prescribed_at_most_seven_variable_indices hn e he j hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.SignedPrescribed
