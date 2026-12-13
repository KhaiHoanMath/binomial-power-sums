import BinomialPowerSums.CompanionJetsCriterion
import Mathlib.Algebra.BigOperators.Intervals

/-! # Transcendence degree of the full tuple for a finite set of labels -/

namespace BinomialPowerSums.CompanionJets

open Finset
open scoped LaurentSeries RatFunc PowerSeries
noncomputable section

namespace Label

theorem homogeneous_le_width (f : Label) : f.homogeneous ≤ f.width := by
  cases f <;> simp only [homogeneous, exponent, width] <;> omega

def contribution (f : Label) :=
  f.width * f.order - f.homogeneous.choose 2 - f.correction * f.homogeneous

/-- In particular no deficit is charged for an inhomogeneous companion. -/
theorem total_depth (f : Label) :
    ∑ j : Fin f.width, f.depth j = f.contribution := by
  let loss (i : ℕ) := if i < f.homogeneous then i + f.correction else 0
  have hl : (∑ i ∈ range f.width, loss i) =
      f.homogeneous.choose 2 + f.correction * f.homogeneous := by
    rw [← Nat.add_sub_of_le f.homogeneous_le_width, sum_range_add]
    have ht : (∑ i ∈ range (f.width - f.homogeneous), loss (f.homogeneous+i)) = 0 := by
      apply sum_eq_zero
      intro i _
      exact if_neg (by omega)
    rw [ht, add_zero]
    have hs : (∑ i ∈ range f.homogeneous, loss i) =
        ∑ i ∈ range f.homogeneous, (i + f.correction) :=
      sum_congr rfl fun _ hi ↦ if_pos (mem_range.mp hi)
    rw [hs, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul,
      Nat.choose_two_right, mul_comm f.correction]
  have he : (∑ j : Fin f.width, f.depth j) + (∑ j : Fin f.width, loss j.val) =
      f.width * f.order := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin f.width, f.order := by
        apply sum_congr rfl
        intro i _
        have h := f.homogeneous_lt_order
        unfold depth loss correction
        split_ifs <;> omega
      _ = _ := by simp
  rw [Fin.sum_univ_eq_sum_range loss, hl] at he
  unfold contribution
  omega

end Label

theorem DegreeSteps.trdeg_eq (h : DegreeSteps) (t : Set Label) [Fintype t] :
    Algebra.trdeg (RatFunc ℂ)
      (IntermediateField.adjoin (RatFunc ℂ) (rows (derivatives (t := t)) Set.univ)) =
        ↑(∑ f : t, f.val.contribution) := by
  obtain ⟨ord, hinj, hs⟩ := h t (Set.toFinite _)
  rw [hs.total hinj, Fintype.sum_sigma]
  simp only [jetLength, Label.total_depth]

end
end BinomialPowerSums.CompanionJets
