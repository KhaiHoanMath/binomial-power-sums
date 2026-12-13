import BinomialPowerSums.FullPrimeBlocks

/-! # Product formula for the two full-prime blocks

Shift each limiting series back to its original block before comparing
Cauchy products. In the second block both indices can cross the first
boundary. This gives the middle summand of the second product formula.
-/
namespace BinomialPowerSums.FullPrimeBlocks
open PowerSeries Filter Finset ArithmeticTransfer
open scoped PowerSeries
noncomputable section
variable {x y a b c d : ℚ⟦X⟧}

theorem First.mul (hx : First x a) (hy : First y c) :
    First (x*y) (a*y+x*c) := by
  refine ⟨hx.safe.mul hy.safe,?_⟩
  intro n
  unfold Tracks
  filter_upwards [hx.safe,hy.safe,hx.val.near n,hy.val.near n,
    eventually_gt_atTop (2*n+2)] with p sx sy u v h hp
  let : Fact p.Prime := ⟨hp⟩
  have hn : n < m p := by unfold m; omega
  simp only [pow_one,one_mul] at u v ⊢
  have hcoeff : coeff n (a*y+x*c) =
      coeff (m p+n) ((X^m p*a)*y+x*(X^m p*c)) := by
    rw [show (X^m p*a)*y+x*(X^m p*c) = X^m p*(a*y+x*c) by ring,
      coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left]
  rw [hcoeff]
  rw [map_add,coeff_mul,coeff_mul,coeff_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply padicNorm.sum_lt' _ zero_lt_one
  rintro ⟨i,j⟩ hij
  have he : i+j=m p+n := mem_antidiagonal.mp hij
  simp only [coeff_X_pow_mul']
  by_cases hi : m p ≤ i
  · have hu := (u hp (i-m p) (by omega)).1
    rw [Nat.add_sub_of_le hi] at hu
    rw [if_pos hi,if_neg (show ¬ m p ≤ j by omega),mul_zero,add_zero,← mul_assoc]
    exact close_right hp hu ((sy hp).1 j (by omega))
  by_cases hj : m p ≤ j
  · have hv := (v hp (j-m p) (by omega)).1
    rw [Nat.add_sub_of_le hj] at hv
    rw [if_neg hi,if_pos hj,zero_mul,zero_add,mul_comm (coeff i x),← mul_assoc,
      mul_comm (coeff i x)]
    exact close_right hp hv ((sx hp).1 i (by omega))
  rw [if_neg hi,if_neg hj,zero_mul,mul_zero,zero_add,sub_zero]
  exact small_mul hp ((sx hp).1 i (by omega)) ((sy hp).1 j (by omega))

theorem Both.mul (hx : Both x a b) (hy : Both y c d) :
    Both (x*y) (a*y+x*c) (b*y+a*c+x*d) := by
  refine ⟨hx.toFirst.mul hy.toFirst,?_⟩
  intro n
  unfold Tracks
  filter_upwards [hx.safe,hy.safe,hx.val.near n,hy.val.near n,hx.second.near n,hy.second.near n,
    eventually_gt_atTop (2*n+2)] with p sx sy u v s t h hp
  let : Fact p.Prime := ⟨hp⟩
  have hn : n < m p := by unfold m; omega
  simp only [pow_one,one_mul] at u v
  have hcoeff : coeff n (b*y+a*c+x*d) =
      coeff (2*m p+n) ((X^(2*m p)*b)*y+(X^m p*a)*(X^m p*c)+x*(X^(2*m p)*d)) := by
    rw [show (X^(2*m p)*b)*y+(X^m p*a)*(X^m p*c)+x*(X^(2*m p)*d) =
      X^(2*m p)*(b*y+a*c+x*d) by rw [two_mul,pow_add]; ring,
      coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left]
  rw [hcoeff]
  rw [map_add,map_add,coeff_mul,coeff_mul,coeff_mul,coeff_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply padicNorm.sum_lt' _ zero_lt_one
  rintro ⟨i,j⟩ hij
  have he : i+j=2*m p+n := mem_antidiagonal.mp hij
  simp only [coeff_X_pow_mul']
  by_cases hi : 2*m p ≤ i
  · have hu := (s hp (i-2*m p) (by omega)).1
    rw [Nat.add_sub_of_le hi] at hu
    rw [if_pos hi,if_neg (show ¬ m p ≤ j by omega),if_neg (show ¬ 2*m p ≤ j by omega),
      mul_zero,mul_zero,add_zero,add_zero,← mul_assoc]
    exact close_right hp hu ((sy hp).1 j (by omega))
  by_cases hj : 2*m p ≤ j
  · have hv := (t hp (j-2*m p) (by omega)).1
    rw [Nat.add_sub_of_le hj] at hv
    rw [if_neg hi,if_neg (show ¬ m p ≤ i by omega),if_pos hj,zero_mul,zero_mul,
      zero_add,zero_add,mul_comm (coeff i x),← mul_assoc,mul_comm (coeff i x)]
    exact close_right hp hv ((sx hp).1 i (by omega))
  rw [if_neg hi,if_neg hj,zero_mul,zero_add,mul_zero,add_zero,sq,mul_mul_mul_comm]
  by_cases hi' : m p ≤ i
  · by_cases hj' : m p ≤ j
    · have hu := u hp (i-m p) (by omega)
      have hv := v hp (j-m p) (by omega)
      rw [Nat.add_sub_of_le hi'] at hu
      rw [Nat.add_sub_of_le hj'] at hv
      rw [if_pos hi',if_pos hj']
      exact close_mul hp hu.1 hv.1 hu.2.1 hv.2.2
    rw [if_neg hj',mul_zero,sub_zero,mul_left_comm]
    exact small_mul hp ((sx hp).2 i (by omega)) ((sy hp).1 j (by omega))
  rw [if_neg hi',zero_mul,sub_zero,mul_assoc]
  exact small_mul hp ((sx hp).1 i (by omega)) ((sy hp).2 j (by omega))

end
end BinomialPowerSums.FullPrimeBlocks
