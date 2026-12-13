import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # Uniform discrete Chebyshev systems from exponential asymptotics

Distinct positive exponential rates give more than eventual independence
of consecutive samples. Beyond one common threshold, every increasing
tuple of sample indices has a positive evaluation determinant. The
threshold is uniform over the distances between the selected indices.
-/

namespace BinomialPowerSums.DiscreteChebyshev

open Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The evaluation determinant, with samples indexing rows. -/
def evaluation {n : ℕ} (f : Fin n → ℕ → ℝ) (r : Fin n → ℕ) : ℝ :=
  Matrix.det (fun i j => f j (r i))

/-- Normalize by the first function, then take one discrete derivative. -/
def difference {n : ℕ} (f : Fin (n+1) → ℕ → ℝ) (i : Fin n) (r : ℕ) : ℝ :=
  f i.succ (r+1)/f 0 (r+1)-f i.succ r/f 0 r

private theorem determinant_interval_sums {n : ℕ} (g : Fin n → ℕ → ℝ)
    (r : Fin (n+1) → ℕ) (hr : StrictMono r) (N : ℕ)
    (hN : ∀ i, N ≤ r i)
    (hg : ∀ t : Fin n → ℕ, StrictMono t → (∀ i, N ≤ t i) → 0 < evaluation g t) :
    0 < Matrix.det (fun i j : Fin n =>
      ∑ t ∈ Ico (r i.castSucc) (r i.succ), g j t) := by
  classical
  let I (i : Fin n) := Ico (r i.castSucc) (r i.succ)
  have he := (Matrix.detRowAlternating.toMultilinearMap :
      MultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ).map_sum_finset
    (fun _ t j => g j t) I
  change Matrix.det (fun i => ∑ t ∈ I i, fun j => g j t) =
    ∑ t ∈ Fintype.piFinset I, evaluation g t at he
  have he' : Matrix.det (fun i j : Fin n => ∑ t ∈ I i, g j t) =
      ∑ t ∈ Fintype.piFinset I, evaluation g t := by
    rw [← he]
    congr 1
    funext i j
    simp only [Finset.sum_apply]
  rw [he']
  apply Finset.sum_pos
  · intro t ht
    have ht' := Fintype.mem_piFinset.mp ht
    apply hg t
    · intro i j hij
      have hi := (mem_Ico.mp (ht' i)).2
      have hj := (mem_Ico.mp (ht' j)).1
      have hm : i.succ ≤ j.castSucc := by
        change i.val+1 ≤ j.val
        have hij' : i.val < j.val := hij
        omega
      exact hi.trans_le ((hr.monotone hm).trans hj)
    · intro i
      exact (hN i.castSucc).trans (mem_Ico.mp (ht' i)).1
  · apply Fintype.piFinset_nonempty.mpr
    intro i
    exact ⟨r i.castSucc,mem_Ico.mpr ⟨le_rfl,hr (by change i.val < i.val+1; omega)⟩⟩

/-- Positive evaluation determinants for the normalized differences imply
positive determinants for the original functions. -/
theorem positive_of_difference {n : ℕ} (f : Fin (n+1) → ℕ → ℝ)
    (r : Fin (n+1) → ℕ) (hr : StrictMono r) (N : ℕ)
    (hN : ∀ i, N ≤ r i) (hf : ∀ i, 0 < f 0 (r i))
    (hg : ∀ t : Fin n → ℕ, StrictMono t → (∀ i, N ≤ t i) →
      0 < evaluation (difference f) t) : 0 < evaluation f r := by
  classical
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => f j (r i)/f 0 (r i)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Fin.cases (A 0) (fun i => A i.succ-A i.castSucc)
  have hAB : A.det=B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun _ => rfl) (fun i j => by dsimp [B]; ring)
  have hB0 : B 0 0=1 := by dsimp [B,A]; exact div_self (hf 0).ne'
  have hBs (i : Fin n) : B i.succ 0=0 := by
    dsimp [B,A]
    rw [div_self (hf i.succ).ne',div_self (hf i.castSucc).ne',sub_self]
  have hB : B.det = Matrix.det (fun i j : Fin n => B i.succ j.succ) := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,hB0,hBs,mul_zero,zero_mul,
      Finset.sum_const_zero,add_zero,Fin.succAbove_zero]
    rfl
  have hsmall : (fun i j : Fin n => B i.succ j.succ) =
      (fun i j => ∑ t ∈ Ico (r i.castSucc) (r i.succ), difference f j t) := by
    funext i j
    dsimp [B,A,difference]
    exact (sum_Ico_sub (fun t => f j.succ t/f 0 t)
      (hr (by change i.val < i.val+1; omega)).le).symm
  have hpos : 0 < A.det := by
    rw [hAB,hB,hsmall]
    exact determinant_interval_sums (difference f) r hr N hN hg
  have he : evaluation f r = (∏ i, f 0 (r i))*A.det := by
    have h := Matrix.det_mul_column (fun i => f 0 (r i)) A
    rw [← h]
    change Matrix.det (fun i j => f j (r i)) = _
    congr 1
    funext i j
    dsimp [A]
    field_simp [(hf i).ne']
  rw [he]
  exact mul_pos (prod_pos fun i _ => hf i) hpos

private theorem quotient_limit (f g : ℕ → ℝ) (a b ρ μ : ℝ)
    (hρ : ρ ≠ 0) (hμ : μ ≠ 0) (hb : b ≠ 0)
    (hf : Tendsto (fun n => f n/ρ^n) atTop (𝓝 a))
    (hg : Tendsto (fun n => g n/μ^n) atTop (𝓝 b)) :
    Tendsto (fun n => (f n/g n)/(ρ/μ)^n) atTop (𝓝 (a/b)) := by
  convert hf.div hg hb using 1
  funext n
  change (f n/g n)/(ρ/μ)^n=(f n/ρ^n)/(g n/μ^n)
  by_cases hgn : g n=0
  · simp [hgn]
  · rw [div_pow]
    field_simp

private theorem difference_limit (f : ℕ → ℝ) (a ρ : ℝ) (hρ : ρ ≠ 0)
    (hf : Tendsto (fun n => f n/ρ^n) atTop (𝓝 a)) :
    Tendsto (fun n => (f (n+1)-f n)/ρ^n) atTop (𝓝 (a*(ρ-1))) := by
  have h := ((hf.comp (tendsto_add_atTop_nat 1)).const_mul ρ).sub hf
  convert h using 1
  · funext n
    dsimp only [Function.comp_apply]
    rw [pow_succ]
    field_simp
  · ring

/-- A common lower cutoff works for every ordered sample tuple of the
given cardinality, with no restrictions on the gaps between its entries. -/
theorem eventually_positive {n : ℕ} (f : Fin n → ℕ → ℝ) (ρ a : Fin n → ℝ)
    (hρ : StrictMono ρ) (hρpos : ∀ i,0 < ρ i) (hapos : ∀ i,0 < a i)
    (hlim : ∀ i,Tendsto (fun r => f i r/(ρ i)^r) atTop (𝓝 (a i))) :
    ∃ N : ℕ,∀ r : Fin n → ℕ,StrictMono r → (∀ i,N ≤ r i) → 0 < evaluation f r := by
  induction n with
  | zero =>
    refine ⟨0,fun r _ _ => ?_⟩
    have hz : evaluation f r = 1 :=
      Matrix.det_fin_zero (A := Matrix.of (fun i j : Fin 0 ↦ f j (r i)))
    exact hz.symm ▸ (zero_lt_one : (0:ℝ) < 1)
  | succ n ih =>
    let μ : Fin n → ℝ := fun i => ρ i.succ/ρ 0
    let b : Fin n → ℝ := fun i => (a i.succ/a 0)*(μ i-1)
    have hμ : StrictMono μ := by
      intro i j hij
      exact (div_lt_div_iff_of_pos_right (hρpos 0)).mpr
        (hρ (Fin.succ_lt_succ_iff.mpr hij))
    have hμ1 (i : Fin n) : 1 < μ i :=
      (one_lt_div (hρpos 0)).mpr (hρ (by change 0 < i.val+1; omega))
    have hb (i : Fin n) : 0 < b i :=
      mul_pos (div_pos (hapos i.succ) (hapos 0)) (sub_pos.mpr (hμ1 i))
    have hglim (i : Fin n) : Tendsto
        (fun r => difference f i r/(μ i)^r) atTop (𝓝 (b i)) :=
      difference_limit (fun r => f i.succ r/f 0 r) (a i.succ/a 0) (μ i)
        (ne_of_gt (lt_trans zero_lt_one (hμ1 i)))
        (quotient_limit (f i.succ) (f 0) (a i.succ) (a 0) (ρ i.succ) (ρ 0)
          (hρpos i.succ).ne' (hρpos 0).ne' (hapos 0).ne' (hlim i.succ) (hlim 0))
    obtain ⟨N,hN⟩ := ih (difference f) μ b hμ
      (fun i => lt_trans zero_lt_one (hμ1 i)) hb hglim
    have hp : ∀ᶠ r in atTop,0 < f 0 r := by
      filter_upwards [(hlim 0).eventually (eventually_gt_nhds (hapos 0))] with r hr
      exact (div_pos_iff_of_pos_right (pow_pos (hρpos 0) r)).mp hr
    obtain ⟨M,hM⟩ := eventually_atTop.mp hp
    refine ⟨max N M,fun r hr hR => ?_⟩
    apply positive_of_difference f r hr N (fun i => le_trans (le_max_left _ _) (hR i))
      (fun i => hM _ (le_trans (le_max_right _ _) (hR i))) hN

end
end BinomialPowerSums.DiscreteChebyshev
