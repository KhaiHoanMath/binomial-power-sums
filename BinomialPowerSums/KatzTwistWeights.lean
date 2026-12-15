import BinomialPowerSums.KatzTwistBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The bounded exceptional weights of a projective twist

If both signs occur (zero counted as a nonnegative entry), we will contract
the corresponding Laurent component. All other weights of degree d lie
in the finite box with opposite corners the constant vectors 0 and d.
-/

namespace BinomialPowerSums.KatzTwist

noncomputable section
open Finset
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {σ : Type}

def Mixed (w : σ → ℤ) : Prop :=
  (∃ i, w i < 0) ∧ ∃ j, 0 ≤ w j

def Bounded (d : ℤ) (w : σ → ℤ) : Prop :=
  ∀ i, w i ∈ Set.Icc (min 0 d) (max 0 d)

instance finiteBounded (σ : Type) [Fintype σ] (d : ℤ) :
    Finite {w : σ → ℤ // Bounded d w} := by
  let f : {w : σ → ℤ // Bounded d w} → σ → Set.Icc (min 0 d) (max 0 d) :=
    fun w i => ⟨w.val i, w.prop i⟩
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun huv i)

theorem Allowed.bounded_of_not_mixed [Fintype σ] {d : ℤ} {s : Finset σ} {w : σ → ℤ}
    (h : Allowed d s w) (hm : ¬ Mixed w) : Bounded d w := by
  intro i
  rw [Set.mem_Icc]
  by_cases hn : ∃ j, w j < 0
  · have hneg (j : σ) : w j < 0 := lt_of_not_ge fun he => hm ⟨hn,j,he⟩
    have hl : -w i ≤ ∑ j, -w j :=
      single_le_sum (f := fun j => -w j) (fun j _ => neg_nonneg.mpr (hneg j).le) (mem_univ i)
    rw [sum_neg_distrib,h.2.1] at hl
    have := hneg i
    omega
  · have hpos (j : σ) : 0 ≤ w j := le_of_not_gt fun he => hn ⟨j,he⟩
    have hu : w i ≤ ∑ j, w j := single_le_sum (f := w) (fun j _ => hpos j) (mem_univ i)
    rw [h.2.1] at hu
    have := hpos i
    omega

end
end BinomialPowerSums.KatzTwist
