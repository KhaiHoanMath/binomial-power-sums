import BinomialPowerSums.DiscreteChebyshev

/-! # From consecutive initial minors to arbitrary discrete samples

All initial minors are required: positivity of the single largest
consecutive minor alone is not a sufficient hypothesis.
-/

namespace BinomialPowerSums.DiscreteChebyshev
open Finset
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The normalized discrete derivative removes the first column from a
consecutive evaluation determinant. -/
theorem consecutive_identity {n : ℕ} (f : Fin (n+1) → ℕ → ℝ) (r : ℕ)
    (hf : ∀ i : Fin (n+1),f 0 (r+i.val) ≠ 0) :
    evaluation f (fun i ↦ r+i.val) =
      (∏ i : Fin (n+1),f 0 (r+i.val))*
        evaluation (difference f) (fun i : Fin n ↦ r+i.val) := by
  classical
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i j ↦ f j (r+i.val)/f 0 (r+i.val)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Fin.cases (A 0) (fun i ↦ A i.succ-A i.castSucc)
  have hAB : A.det=B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ ↦ 1)
      (fun _ ↦ rfl) (fun i j ↦ by dsimp [B]; ring)
  have hB0 : B 0 0=1 := by dsimp [B,A]; exact div_self (hf 0)
  have hBs (i : Fin n) : B i.succ 0=0 := by
    have hs : f 0 (r+(i.val+1)) ≠ 0 := by
      simpa only [Fin.val_succ] using hf i.succ
    have hc : f 0 (r+i.val) ≠ 0 := by
      simpa only [Fin.val_castSucc] using hf i.castSucc
    dsimp [B,A]
    rw [div_self hs,div_self hc,sub_self]
  have hB : B.det=evaluation (difference f) (fun i : Fin n ↦ r+i.val) := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,hB0,hBs,mul_zero,zero_mul,
      Finset.sum_const_zero,add_zero,Fin.succAbove_zero]
    unfold evaluation
    congr 1
  rw [← hB,← hAB,← Matrix.det_mul_column]
  unfold evaluation
  congr 1
  funext i j
  dsimp [A]
  field_simp [hf i]

/-- Every initial block of functions has positive consecutive minors
from the same lower cutoff. This includes the order-one pivot condition. -/
def InitialConsecutivePositive {n : ℕ} (f : Fin n → ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ k (hk : k ≤ n) r, N ≤ r →
    0 < evaluation (fun i : Fin k ↦ f (i.castLE hk)) (fun i ↦ r+i.val)

/-- Positive consecutive initial minors of all orders force positivity
for every increasing sample tuple, independently of its gaps. -/
theorem positive_of_initial_consecutive {n : ℕ} (f : Fin n → ℕ → ℝ) (N : ℕ)
    (h : InitialConsecutivePositive f N)
    (r : Fin n → ℕ) (hr : StrictMono r) (hR : ∀ i,N ≤ r i) :
    0 < evaluation f r := by
  induction n with
  | zero =>
    have hz : evaluation f r = 1 :=
      Matrix.det_fin_zero (A := Matrix.of (fun i j : Fin 0 ↦ f j (r i)))
    exact hz.symm ▸ (zero_lt_one : (0:ℝ) < 1)
  | succ n ih =>
    have hp (t : ℕ) (ht : N ≤ t) : 0 < f 0 t := by
      have hh := h 1 (by omega) t ht
      simpa only [evaluation,Matrix.det_fin_one,Fin.val_zero,Nat.add_zero,Fin.castLE_zero] using hh
    have hg : InitialConsecutivePositive (difference f) N := by
      intro k hk t ht
      let F : Fin (k+1) → ℕ → ℝ := fun i ↦ f (i.castLE (Nat.succ_le_succ hk))
      have hF : 0 < evaluation F (fun i ↦ t+i.val) :=
        h (k+1) (Nat.succ_le_succ hk) t ht
      have hFp (i : Fin (k+1)) : 0 < F 0 (t+i.val) := hp _ (by omega)
      rw [consecutive_identity F t (fun i ↦ (hFp i).ne')] at hF
      have hprod : 0 < ∏ i : Fin (k+1),F 0 (t+i.val) :=
        Finset.prod_pos fun i _ ↦ hFp i
      have hgpos := (mul_pos_iff_of_pos_left hprod).mp hF
      exact hgpos
    apply positive_of_difference f r hr N hR (fun i ↦ hp _ (hR i))
    intro t ht hT
    exact ih (difference f) hg t ht hT

end
end BinomialPowerSums.DiscreteChebyshev
