import BinomialPowerSums.CertificateRows

/-! # Conversion between backward and forward binomial certificates -/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset
noncomputable section

/-- A first difference based at the larger row `n+L`. -/
def differenceAt (ε : K) (r L : ℕ) (z : F) : F :=
  RatFunc.C ε * (emb (line L)/emb (X+1))^r * translate z-z

theorem rowNumerator_ne (r j : ℕ) : rowNumerator r j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro t _
  apply pow_ne_zero
  intro hz
  have hrow : row = RatFunc.C (-((t+1:ℕ):ℚ)) := by
    rw [map_neg,map_natCast]
    linear_combination hz
  have he := congrArg RatFunc.intDegree hrow
  rw [show row=(RatFunc.X:K) from rfl,RatFunc.intDegree_X,RatFunc.intDegree_C] at he
  omega

private theorem be (r j : ℕ) : emb (block r j) ≠ 0 :=
  (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr (block_ne r j)

private theorem tc (a : K) : translate (RatFunc.C a) = RatFunc.C a := by
  simpa only [RatFunc.algebraMap_C,taylor_C] using translate_emb (C a)

/-- Multiplication by the quotient of rows conjugates the binomial
summation difference taken at `n+L` to the one at `n`. -/
theorem conjugate (ε : K) (r L : ℕ) (z : F) :
    difference ε r (rowRatio r L * z) = rowRatio r L * differenceAt ε r L z := by
  have he := congrArg emb (shift_block r L)
  simp only [map_mul,map_pow] at he
  have hb : emb (taylor 1 (block r L)) ≠ 0 := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr
    (by change (block r L).comp (X+C 1) ≠ 0; exact comp_X_add_C_ne_zero_iff.mpr (block_ne r L))
  have hw : emb (line 0)^r/emb (taylor 1 (block r L))=emb (line L)^r/emb (block r L) :=
    (div_eq_div_iff hb (be r L)).mpr he.symm
  simp only [difference,differenceAt,rowRatio,map_mul,map_div₀,tc,translate_emb,div_pow]
  rw [show C row-X = line 0 by simp [line]]
  linear_combination (RatFunc.C ε* RatFunc.C (rowNumerator r L) * translate z / emb (X+1)^r) * hw

/-- The product of the full row ratio and a falling factor at its upper
endpoint equals the lower selected row ratio times a scalar in ℚ(n). -/
theorem conjugate_factor (r : ℕ) {j L : ℕ} (h : j≤L) :
    rowRatio r L * emb (tailBlock r j L) =
      RatFunc.C (rowNumerator r L / rowNumerator r j) * rowRatio r j := by
  let n := rowNumerator r j
  have hn : RatFunc.C n ≠ 0 := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr (rowNumerator_ne r j)
  have ht : emb (tailBlock r j L) ≠ 0 := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr
    (prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (line_ne _)))
  simp only [rowRatio,map_div₀,block_split r h,map_mul]
  change _ = RatFunc.C _ / RatFunc.C n * (RatFunc.C n/emb (block r j))
  field_simp [hn,be r j,ht]

/-- An authentic polynomial falling-factor identity on the largest row
produces an authentic rational certificate for the selected forward shifts. -/
theorem forward_of_largest_row {m : ℕ} (ε : K) (r q : ℕ) (c : Fin (m+1) → K) {z : F}
    (h : differenceAt ε r (q*m) z =
      ∑ i,RatFunc.C (c i) * emb (tailBlock r (q*i.val) (q*m))) :
    difference ε r (rowRatio r (q*m)*z) =
      target r q (fun i => c i * (rowNumerator r (q*m)/rowNumerator r (q*i.val))) := by
  rw [conjugate,h,target,mul_sum]
  apply sum_congr rfl
  intro i _
  have hh := conjugate_factor r (Nat.mul_le_mul_left q (Nat.le_of_lt_succ i.isLt))
  rw [map_mul]
  linear_combination RatFunc.C (c i) * hh

end
end BinomialPowerSums.RationalCertificate
