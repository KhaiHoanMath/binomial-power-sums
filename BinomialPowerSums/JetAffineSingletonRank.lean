import BinomialPowerSums.JetAffineSingletonTower

/-!
# The derivative field of an arbitrary rational germ span in one label

Let S be the span of the chosen recurrence germs, m its dimension and
a the dimension of its intersection with the homogeneous subspace.
For a label with full classical image the degree is
m*d - choose(a,2) - e*a. This includes dependent lists and arbitrary
finite changes of representative.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ


namespace GermJets

open RationalGermDerivativeFields SeedMixture Module Filter

local notation "G" => Submodule ℚ SequenceGerm

attribute [local instance] tailsBase tailsModule tailsTower

private theorem count (f : Label) {a b m : ℕ} (ha : a ≤ f.homogeneous) (hm : a + b = m) :
    (∑ i : Fin a, TaylorColumns.lengths f i) + b * f.order =
      m * f.order - a.choose 2 - f.correction*a := by
  let loss (j : ℕ) := j + f.correction
  have hsum : (∑ i : Fin a, TaylorColumns.lengths f i) +
      ∑ i : Fin a, loss i.val = a*f.order := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin a, f.order := by
        apply Finset.sum_congr rfl
        intro i _
        have h := f.homogeneous_lt_order
        unfold TaylorColumns.lengths SeedGalois.blockLength loss Label.correction
        simp only [even_iff_two_dvd]
        split <;> omega
      _ = _ := by simp
  have hl : (∑ i : Fin a, loss i.val) = a.choose 2 + f.correction*a := by
    rw [Fin.sum_univ_eq_sum_range loss]
    unfold loss
    rw [Finset.sum_add_distrib,Finset.sum_range_id,Finset.sum_const,Finset.card_range,
      smul_eq_mul,Nat.choose_two_right,mul_comm f.correction]
  rw [hl] at hsum
  rw [← hm,add_mul]
  omega

variable {I : Type} (f : Label) (u : I → ℕ → ℚ)

/-- Dimension of the homogeneous part of the span of the observed germs. -/
def homogeneousRank := finrank ℚ ↥(germSpan u ⊓ low f)

/-- The dimension formula for the complete derivative field. -/
def degree := germRank u * f.order - (homogeneousRank f u).choose 2 -
  f.correction * homogeneousRank f u

theorem rank_formula [Fintype I] (hu : ∀ i, (u i : SequenceGerm) ∈ f.solutions)
    (hg : f.classicalImage) :
    Algebra.trdeg K (field u) = ↑(degree f u) := by
  let S := germSpan u
  let H := low f
  let P := S ⊓ H
  have hs : S ≤ f.solutions := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hu i)
  have := finite_solutions f
  have := finite_subspace hs
  have := finite_subspace (low_le f)
  have hp : P ≤ H := inf_le_right
  obtain ⟨W,hw,hpw,hm⟩ := complement (show P ≤ S from inf_le_left)
  have := finite_subspace hw
  obtain ⟨v,hv,hi,ht⟩ := low_representatives f P hp
  obtain ⟨w,_,hw'⟩ := representatives W
  have hspan : germSpan (Sum.elim v w) = S := by rw [span_sum,hv,hw',hpw]
  have he : H ⊔ W = S ⊔ H := by
    calc
      H ⊔ W = (H ⊔ P) ⊔ W := by rw [sup_eq_left.mpr hp]
      _ = S ⊔ H := by rw [sup_assoc,hpw,sup_comm]
  have hr : finrank ℚ ↥(low f ⊔ germSpan w) = f.homogeneous + Fintype.card (Fin (finrank ℚ W)) := by
    rw [hw',he,Fintype.card_fin,← low_rank]
    have he' := Submodule.finrank_sup_add_finrank_inf_eq S H
    change finrank ℚ ↥(S ⊔ H) + finrank ℚ P = finrank ℚ S + finrank ℚ H at he'
    change _ = finrank ℚ H + _
    omega
  have hx := adapted_trdeg f v w (hw'.le.trans (hw.trans hs)) hg (hv.le.trans hp) hr
    (low_trdeg f hg v hi ht)
  have hle : finrank ℚ P ≤ f.homogeneous := (Submodule.finrank_mono hp).trans_eq (low_rank f)
  rw [Fintype.card_fin,count f hle hm,field_eq_of_germSpan_eq (Sum.elim v w) u hspan] at hx
  exact hx

end GermJets

end
end BinomialPowerSums.CompanionJets
