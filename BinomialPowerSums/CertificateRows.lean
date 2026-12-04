import BinomialPowerSums.CertificateOperator

/-! # Clearing the selected row shifts of a rational telescoping identity -/

namespace BinomialPowerSums.RationalCertificate

open Polynomial Finset
noncomputable section

/-- The factor `n+h−k` in the prospective denominator. -/
def line (h : ℕ) : K[X] := C (row+(h:K))-X

/-- The candidate common summation-index denominator of the first `L` row shifts. -/
def block (r L : ℕ) : K[X] := ∏ h ∈ range L, line (h+1)^r

/-- The parameter-only numerator of the `j`th row ratio. -/
def rowNumerator (r j : ℕ) : K := ∏ h ∈ range j, (row+((h+1:ℕ):K))^r

/-- The row quotient `f(n+j,k)/f(n,k)` after cancellation. -/
def rowRatio (r j : ℕ) : F := RatFunc.C (rowNumerator r j) / emb (block r j)

/-- The symbolic right-hand side for shifts of spacing `q`. -/
def target {m : ℕ} (r q : ℕ) (p : Fin (m+1) → K) : F :=
  ∑ i, RatFunc.C (p i) * rowRatio r (q*i.val)

/-- The quotient of the full factor block by the first `j` factors. -/
def tailBlock (r j L : ℕ) : K[X] := ∏ h ∈ range (L-j), line (j+h+1)^r

/-- The full numerator after clearing the denominators of the row shifts. -/
def clearedTarget {m : ℕ} (r q : ℕ) (p : Fin (m+1) → K) : K[X] :=
  ∑ i, C (p i * rowNumerator r (q*i.val)) * tailBlock r (q*i.val) (q*m)

theorem line_ne (h : ℕ) : line h ≠ 0 := by
  rw [line,← neg_sub,neg_ne_zero]
  exact X_sub_C_ne_zero _

theorem block_ne (r L : ℕ) : block r L ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (line_ne _))

theorem block_split (r : ℕ) {j L : ℕ} (h : j≤L) :
    block r L = block r j*tailBlock r j L := by
  unfold block tailBlock
  conv_lhs => rw [← Nat.add_sub_of_le h,prod_range_add]

theorem target_cleared {m : ℕ} (r q : ℕ) (p : Fin (m+1) → K) :
    emb (block r (q*m)) * target r q p = emb (clearedTarget r q p) := by
  simp only [target,clearedTarget,mul_sum,map_sum]
  apply sum_congr rfl
  intro i _
  have hi : q*i.val ≤ q*m := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)
  have hn := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr (block_ne r (q*i.val))
  rw [block_split r hi,rowRatio]
  simp only [map_mul,RatFunc.algebraMap_C]
  field_simp

private theorem taylor_line (h : ℕ) : taylor 1 (line (h+1)) = line h := by
  simp [line,taylor]
  ring

/-- Shifting the whole denominator one step exchanges only its endpoints. -/
theorem shift_block (r L : ℕ) : line L^r * taylor 1 (block r L) = line 0^r * block r L := by
  induction L with
  | zero => simp [block,taylor]
  | succ L ih =>
    rw [show block r (L+1) = block r L * line (L+1)^r by simp [block,prod_range_succ],
      taylor_mul,taylor_pow,taylor_line]
    linear_combination line (L+1)^r * ih

/-- Multiplying a rational certificate by the universal row denominator
converts the rational identity into one whose right-hand side is polynomial. -/
theorem weighted_difference {m : ℕ} (ε : K) (r q : ℕ) (p : Fin (m+1) → K) {b : F}
    (h : difference ε r b = target r q p) :
    let H := emb (block r (q*m))*b
    RatFunc.C ε * emb (line (q*m)^r) * translate H - emb ((X+1)^r) * H =
      emb ((X+1)^r*clearedTarget r q p) := by
  dsimp only
  have he := congrArg emb (shift_block r (q*m))
  simp only [map_mul,map_pow] at he
  have hx0 : emb (X+1) ≠ 0 := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr
    (by simpa using (X_add_C_ne_zero (1:K)))
  have hh : RatFunc.C ε * emb (line 0)^r * translate b - emb (X+1)^r*b =
      emb (X+1)^r*target r q p := by
    change RatFunc.C ε*(emb (C row-X)/emb (X+1))^r * translate b - b = _ at h
    rw [div_pow] at h
    rw [line,Nat.cast_zero,add_zero]
    field_simp [hx0] at h
    linear_combination h
  rw [map_mul,translate_emb,map_mul,←target_cleared]
  simp only [map_pow]
  linear_combination RatFunc.C ε * translate b * he + emb (block r (q*m))* hh

end
end BinomialPowerSums.RationalCertificate
