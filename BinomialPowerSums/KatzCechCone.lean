import BinomialPowerSums.KatzTwistSigns
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Contraction of the augmented ordered simplex

The formula on all finite subsets includes the correction in degree zero.
-/
namespace BinomialPowerSums.KatzCech
noncomputable section
open Finset
open KatzTwist (sign sign_sq sign_erase)

variable {σ M : Type} [LinearOrder σ] [AddCommGroup M]

def delta (x : Finset σ → M) (s : Finset σ) : M :=
  ∑ i ∈ s, sign s i • x (s.erase i)

def cone (j : σ) (x : Finset σ → M) (s : Finset σ) : M :=
  if j ∈ s then 0 else sign (insert j s) j • x (insert j s)

theorem delta_cone (j : σ) (x : Finset σ → M) (s : Finset σ) :
    delta (cone j x) s + cone j (delta x) s = x s := by
  change _ + (if j ∈ s then 0 else sign (insert j s) j • delta x (insert j s)) = _
  by_cases hj : j ∈ s
  · rw [if_pos hj,add_zero,delta,sum_eq_single_of_mem j hj]
    · rw [cone,if_neg (notMem_erase j s),insert_erase hj,← mul_smul,sign_sq,one_smul]
    · intro i hi hij
      rw [cone,if_pos (mem_erase.mpr ⟨hij.symm,hj⟩),smul_zero]
  rw [if_neg hj,delta,delta,sum_insert hj,smul_add,← mul_smul,
    sign_sq,one_smul,erase_insert hj,Finset.smul_sum,add_comm (x s),← add_assoc,
    ← sum_add_distrib]
  suffices h : (∑ i ∈ s, (sign s i • cone j x (s.erase i) +
      sign (insert j s) j • sign (insert j s) i • x ((insert j s).erase i))) = 0 by
    rw [h,zero_add]
  apply sum_eq_zero
  intro i hi
  have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
  have hn : j ∉ s.erase i := fun h => hj (mem_erase.mp h).2
  have he := sign_erase (insert j s) (mem_insert_self j s) (mem_insert_of_mem hi) hji
  rw [erase_insert hj] at he
  have he' : sign s i * sign ((insert j s).erase i) j =
      -(sign (insert j s) j * sign (insert j s) i) := by
    calc
      _ = sign (insert j s) j * (sign (insert j s) j * sign s i) *
          sign ((insert j s).erase i) j := by rw [← mul_assoc,sign_sq,one_mul]
      _ = _ := by rw [he,mul_neg,neg_mul,mul_assoc,mul_assoc,sign_sq,mul_one]
  rw [cone,if_neg hn,← erase_insert_of_ne hji,← mul_smul,← mul_smul,he',neg_smul,neg_add_cancel]

end
end BinomialPowerSums.KatzCech
