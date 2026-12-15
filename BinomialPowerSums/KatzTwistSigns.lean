import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Signs on the ordered Čech complex

A degree q−1 cochain has one entry for each q-element subset.
The incidence signs count the elements before a given vertex.
-/

namespace BinomialPowerSums.KatzTwist

noncomputable section
open Finset
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {σ : Type} [LinearOrder σ]

abbrev Face (σ : Type) (q : ℕ) := {s : Finset σ // s.card = q}

def sign (s : Finset σ) (i : σ) : ℤ := (-1)^((s.filter (· < i)).card)

def face {q : ℕ} (s : Face σ (q+1)) (i : σ) (hi : i ∈ s.val) : Face σ q :=
  ⟨s.val.erase i,by rw [card_erase_of_mem hi,s.prop,Nat.succ_sub_one]⟩

theorem sign_sq (s : Finset σ) (i : σ) : sign s i * sign s i = 1 := by
  rw [sign,← mul_pow]
  simp

theorem sign_erase_lt (s : Finset σ) {i j : σ} (hi : i ∈ s) (hij : i < j) :
    sign (s.erase i) j = -sign s j := by
  have hm : i ∈ s.filter (· < j) := mem_filter.mpr ⟨hi,hij⟩
  have he : ((s.filter (· < j)).erase i).card + 1 = (s.filter (· < j)).card :=
    card_erase_add_one hm
  unfold sign
  rw [filter_erase,← he,pow_succ,mul_neg_one,neg_neg]

theorem sign_erase_le (s : Finset σ) {i j : σ} (hij : j ≤ i) :
    sign (s.erase i) j = sign s j := by
  have hm : i ∉ s.filter (· < j) := fun h => hij.not_gt (mem_filter.mp h).2
  rw [sign,filter_erase,erase_eq_of_notMem hm]
  rfl

theorem sign_erase (s : Finset σ) {i j : σ} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    sign s i * sign (s.erase i) j = -(sign s j * sign (s.erase j) i) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [sign_erase_lt s hi h,sign_erase_le s h.le,mul_neg,mul_comm]
  · rw [sign_erase_le s h.le,sign_erase_lt s hj h,mul_neg,neg_neg,mul_comm]

end
end BinomialPowerSums.KatzTwist
