import BinomialPowerSums.FullPrimeFlow
import BinomialPowerSums.CoincidentRationalDigitLaw

/-! # The first full-prime operation at arbitrary denominator weight

The scale is `p^k`, while the coefficient block is always `p+n`.
The product rule uses the fact that two indices cannot both reach the
first prime boundary inside that block. This is the weighted operation
needed by companions of every positive index.
-/
namespace BinomialPowerSums.WeightedPrimeBlocks
open PowerSeries Filter Finset ArithmeticTransfer PrimeJet
open scoped PowerSeries
noncomputable section

def Safe (k : ℕ) (x : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    (∀ n < p, padicNorm p (coeff n x) ≤ 1) ∧
    (∀ n < 2*p, padicNorm p ((p:ℚ)^k*coeff n x) ≤ 1)

structure First (k : ℕ) (x a : ℚ⟦X⟧) : Prop where
  positive : 0 < k
  safe : Safe k x
  val : ∀ n, Tracks (fun p ↦ (p:ℚ)^k*coeff (p+n) x) (coeff n a)

theorem scale_norm {p : ℕ} (hp : p.Prime) (k : ℕ) :
    padicNorm p ((p:ℚ)^k) = ((p:ℚ)^k)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,padicNorm.mul,ih,padicNorm.padicNorm_p_of_prime,mul_inv]

theorem scale_norm_le_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    padicNorm p ((p:ℚ)^k) ≤ 1 := by
  rw [scale_norm hp]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))

theorem scale_small {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    padicNorm p ((p:ℚ)^k) < 1 := by
  rw [scale_norm hp]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hp.one_lt) hk.ne')

variable {k l : ℕ} {x y a b : ℚ⟦X⟧}

theorem Safe.add (hx : Safe k x) (hy : Safe k y) : Safe k (x+y) := by
  filter_upwards [hx,hy] with p h₁ h₂ hp
  let : Fact p.Prime := ⟨hp⟩
  constructor <;> intro n hn <;> rw [map_add]
  · exact padicNorm.nonarchimedean.trans (max_le ((h₁ hp).1 n hn) ((h₂ hp).1 n hn))
  · rw [mul_add]
    exact padicNorm.nonarchimedean.trans (max_le ((h₁ hp).2 n hn) ((h₂ hp).2 n hn))

theorem Safe.mul (hx : Safe k x) (hy : Safe k y) : Safe k (x*y) := by
  filter_upwards [hx,hy] with p h₁ h₂ hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n hn
    rw [coeff_mul]
    apply padicNorm.sum_le' _ zero_le_one
    rintro ⟨i,j⟩ hij
    have he := mem_antidiagonal.mp hij
    rw [padicNorm.mul]
    exact mul_le_one₀ ((h₁ hp).1 i (by omega)) (padicNorm.nonneg _) ((h₂ hp).1 j (by omega))
  · intro n hn
    rw [coeff_mul,Finset.mul_sum]
    apply padicNorm.sum_le' _ zero_le_one
    rintro ⟨i,j⟩ hij
    have he := mem_antidiagonal.mp hij
    by_cases hi : i < p
    · rw [mul_left_comm,padicNorm.mul]
      exact mul_le_one₀ ((h₁ hp).1 i hi) (padicNorm.nonneg _) ((h₂ hp).2 j (by omega))
    · rw [← mul_assoc,padicNorm.mul]
      exact mul_le_one₀ ((h₁ hp).2 i (by omega)) (padicNorm.nonneg _) ((h₂ hp).1 j (by omega))

theorem First.add (hx : First k x a) (hy : First k y b) : First k (x+y) (a+b) := by
  refine ⟨hx.positive,hx.safe.add hy.safe,?_⟩
  intro n
  simpa only [map_add,mul_add] using (hx.val n).add (hy.val n)

theorem First.zero (h : First k 0 a) : a=0 := by
  ext n
  exact (h.val n).zero_of_eventually_zero (by simp)

theorem First.near (hx : First k x a) (d : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i ≤ d,
      padicNorm p ((p:ℚ)^k*coeff (p+i) x-coeff i a) < 1 := by
  have h := (eventually_all_finset (range (d+1))).mpr (fun i _ ↦ hx.val i)
  filter_upwards [h] with p hp hprime i hi
  exact hp i (mem_range_succ_iff.mpr hi) hprime

theorem First.mul (hx : First k x a) (hy : First k y b) :
    First k (x*y) (a*y+x*b) := by
  refine ⟨hx.positive,hx.safe.mul hy.safe,?_⟩
  intro n
  filter_upwards [hx.safe,hy.safe,hx.near n,hy.near n,eventually_gt_atTop (2*n+2)]
    with p sx sy u v h hp
  let : Fact p.Prime := ⟨hp⟩
  have hn : n < p := by omega
  have hcoeff : coeff n (a*y+x*b) =
      coeff (p+n) ((X^p*a)*y+x*(X^p*b)) := by
    rw [show (X^p*a)*y+x*(X^p*b)=X^p*(a*y+x*b) by ring,
      coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left]
  change padicNorm p ((p:ℚ)^k*coeff (p+n) (x*y)-coeff n (a*y+x*b)) < 1
  rw [hcoeff,map_add,coeff_mul,coeff_mul,coeff_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply padicNorm.sum_lt' _ zero_lt_one
  rintro ⟨i,j⟩ hij
  have he : i+j=p+n := mem_antidiagonal.mp hij
  simp only [coeff_X_pow_mul']
  by_cases hi : p ≤ i
  · have hu := u hp (i-p) (by omega)
    rw [Nat.add_sub_of_le hi] at hu
    rw [if_pos hi,if_neg (show ¬p ≤ j by omega),mul_zero,add_zero,← mul_assoc]
    exact FullPrimeBlocks.close_right hp hu ((sy hp).1 j (by omega))
  by_cases hj : p ≤ j
  · have hv := v hp (j-p) (by omega)
    rw [Nat.add_sub_of_le hj] at hv
    rw [if_neg hi,if_pos hj,zero_mul,zero_add,mul_comm (coeff i x),← mul_assoc,
      mul_comm (coeff i x)]
    exact FullPrimeBlocks.close_right hp hv ((sx hp).1 i (by omega))
  rw [if_neg hi,if_neg hj,zero_mul,mul_zero,zero_add,sub_zero,padicNorm.mul,padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _)
    (mul_le_one₀ ((sx hp).1 i (by omega)) (padicNorm.nonneg _) ((sy hp).1 j (by omega)))).trans_lt
      (scale_small hp hx.positive)

theorem First.of_full {x a : ℚ⟦X⟧} (h : FullPrimeBlocks.First x a) : First 1 x a := by
  refine ⟨by decide,?_,?_⟩
  · simpa only [Safe,FullPrimeBlocks.Safe,FullPrimeBlocks.m,FullPrimeBlocks.w,pow_one]
      using h.safe
  · intro n
    simpa only [FullPrimeBlocks.AtBlock,FullPrimeBlocks.m,FullPrimeBlocks.w,pow_one,one_mul]
      using h.val n

/-- Raising the denominator scale kills a lower-weight first residue. -/
theorem First.raise (h : First k x a) (hkl : k < l) : First l x 0 := by
  refine ⟨h.positive.trans hkl,?_,?_⟩
  · filter_upwards [h.safe] with p hs hp
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨(hs hp).1,?_⟩
    intro n hn
    rw [show l=l-k+k by omega,pow_add,mul_assoc,padicNorm.mul]
    exact mul_le_one₀ (scale_norm_le_one hp _) (padicNorm.nonneg _) ((hs hp).2 n hn)
  · intro n
    simpa only [map_zero] using (h.val n).higher_weight hkl

theorem First.const (hk : 0 < k) (h : x ∈ rationalRing FullPrimeBlocks.window 0) :
    First k x 0 := by
  have h₁ := First.of_full (FullPrimeBlocks.Both.const h).toFirst
  by_cases hk1 : k=1
  · simpa only [hk1] using h₁
  · exact h₁.raise (by omega)

theorem First.rational_constant (hk : 0 < k) (q : ℚ) : First k (C q) 0 :=
  First.const hk (FullPrimeBlocks.rational_constant_mem q)

theorem First.sub (hx : First k x a) (hy : First k y b) : First k (x-y) (a-b) := by
  have h := hx.add ((First.rational_constant hx.positive (-1)).mul hy)
  simpa only [map_neg,map_one,neg_one_mul,zero_mul,zero_add,sub_eq_add_neg] using h

end
end BinomialPowerSums.WeightedPrimeBlocks
