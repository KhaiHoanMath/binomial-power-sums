import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Strict positivity of the product determinants of Proposition A.4

Normalize each row at the first node, then subtract its predecessor.
The remaining rows are positive combinations supported on successive
disjoint intervals of indices. This proves strict positivity by induction,
without the path model or integration of generalized Vandermonde minors.
-/

namespace BinomialPowerSums.PositiveProductMinors

open Finset Matrix
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Q (c : ℕ → K) (b : ℕ) (x : K) : K := ∏ i ∈ range b, (x + c i)

theorem Q_pos {c : ℕ → K} (hc : ∀ i, 0 ≤ c i) {x : K} (hx : 0 < x) (b : ℕ) :
    0 < Q c b x := prod_pos fun i _ => add_pos_of_pos_of_nonneg hx (hc i)

theorem difference {c : ℕ → K} (hc : ∀ i, 0 ≤ c i) {x : K} (hx : 0 < x)
    (y : K) {a b : ℕ} (hab : a ≤ b) :
    (Q c b x)⁻¹ * Q c b y - (Q c a x)⁻¹ * Q c a y =
    (y-x) * ∑ i ∈ Ico a b, (Q c (i+1) x)⁻¹ * Q c i y := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, mul_add, ← ih]
    have hn := (Q_pos hc hx b).ne'
    have hp := (add_pos_of_pos_of_nonneg hx (hc b)).ne'
    have hs (t : K) : Q c (b+1) t = Q c b t * (t+c b) := prod_range_succ _ _
    rw [hs, hs]
    field_simp
    ring

private theorem positive_sums {n : ℕ} (I : Fin n → Finset ℕ)
    (hne : ∀ i, (I i).Nonempty) (g : ℕ → Fin n → K)
    (h : ∀ b : Fin n → ℕ, (∀ i, b i ∈ I i) → 0 < (Matrix.of fun i j => g (b i) j).det) :
    0 < (Matrix.of fun i j => ∑ u ∈ I i, g u j).det := by
  have he : (Matrix.of fun i j => ∑ u ∈ I i, g u j) =
      Matrix.of (fun i => ∑ u ∈ I i, g u) := by
    ext i j
    simp [Finset.sum_apply]
  rw [he]
  change 0 < (Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap
    (fun i => ∑ u ∈ I i, g u)
  rw [MultilinearMap.map_sum_finset _ (fun (_ : Fin n) (u : ℕ) => g u) I]
  exact sum_pos (fun b hb => h b (Fintype.mem_piFinset.mp hb))
    (Fintype.piFinset_nonempty.mpr hne)

/-- Any increasing subsequence of partial products, evaluated at any
strictly increasing positive nodes. Repetitions in the list of constants
are allowed, including the blocks of length r in Appendix A. -/
theorem det_pos {c : ℕ → K} (hc : ∀ i, 0 ≤ c i) {n : ℕ}
    (a : Fin n → ℕ) (x : Fin n → K) (ha : StrictMono a) (hx : StrictMono x)
    (hp : ∀ j, 0 < x j) :
    0 < (Matrix.of fun i j => Q c (a i) (x j)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    let v (i : Fin (n+1)) := (Q c (a i) (x 0))⁻¹
    let A := Matrix.of fun i j => Q c (a i) (x j)
    let B := Matrix.of fun i j => v i * A i j
    let C : Matrix (Fin (n+1)) (Fin (n+1)) K :=
      Matrix.of (Fin.cases (B 0) fun i => fun j => B i.succ j - B i.castSucc j)
    have hB (i : Fin (n+1)) : B i 0 = 1 := inv_mul_cancel₀ (Q_pos hc (hp 0) (a i)).ne'
    have hBC : B.det = C.det := by
      apply det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      · intro j
        rfl
      · intro i j
        simp [C]
    have hC : C.det = (C.submatrix Fin.succ Fin.succ).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simp [C, hB]
    let I (i : Fin n) := Ico (a i.castSucc) (a i.succ)
    let g (b : ℕ) (j : Fin n) := (Q c (b+1) (x 0))⁻¹ * Q c b (x j.succ)
    let D := Matrix.of fun i j => ∑ b ∈ I i, g b j
    have hab (i : Fin n) : a i.castSucc < a i.succ := ha i.castSucc_lt_succ
    have hD : 0 < D.det := by
      apply positive_sums I (fun i => nonempty_Ico.mpr (hab i)) g
      intro b hb
      have hm : StrictMono b := by
        intro i j hij
        exact lt_of_lt_of_le (mem_Ico.mp (hb i)).2
          ((ha.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (mem_Ico.mp (hb j)).1)
      have hh := ih b (fun j => x j.succ) hm (fun _ _ h => hx (Fin.succ_lt_succ_iff.mpr h))
        (fun j => hp j.succ)
      unfold g
      refine lt_of_lt_of_eq ?_ (det_mul_column (fun i => (Q c (b i+1) (x 0))⁻¹)
        (Matrix.of fun i j => Q c (b i) (x j.succ))).symm
      exact mul_pos (prod_pos fun i _ => inv_pos.mpr (Q_pos hc (hp _) _)) hh
    have hCD : C.submatrix Fin.succ Fin.succ =
        Matrix.of fun i j => (x j.succ - x 0) * D i j := by
      ext i j
      exact difference hc (hp 0) (x j.succ) (hab i).le
    have hv : 0 < ∏ i, v i := prod_pos fun i _ => inv_pos.mpr (Q_pos hc (hp _) _)
    have hdet : 0 < B.det := by
      rw [hBC, hC, hCD, det_mul_row (fun j => x j.succ - x 0) D]
      exact mul_pos (prod_pos fun j _ => sub_pos.mpr (hx (Fin.succ_pos j))) hD
    rw [show B.det = (∏ i, v i) * A.det from det_mul_column v A] at hdet
    exact pos_of_mul_pos_right hdet hv.le

end
end BinomialPowerSums.PositiveProductMinors
