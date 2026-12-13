import BinomialPowerSums.ArithmeticTransfer
import BinomialPowerSums.PrimeJetWindows

/-! # Two consecutive half-prime blocks of a rational series

For an odd prime p write m=(p-1)/2. The leading coefficients in blocks
m+n and 2m+n, for fixed n, define the first and second components of a
truncated multiplicative expansion. We keep uniform integral estimates
for the interiors of the blocks, which are needed in the product rule.
-/
namespace BinomialPowerSums.HalfBlocks
open PowerSeries Filter Finset ArithmeticTransfer
open scoped PowerSeries
noncomputable section

def m (p : ℕ) := (p-1)/2
def w (p : ℕ) : ℚ := (-1:ℚ)^((p+1)/2) * p

theorem w_norm {p : ℕ} (hp : p.Prime) : padicNorm p (w p) = (p:ℚ)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  unfold w
  rcases neg_one_pow_eq_or ℚ ((p+1)/2) with h|h <;> rw [h] <;>
    simp [padicNorm.neg,padicNorm.padicNorm_p_of_prime]

theorem w_small {p : ℕ} (hp : p.Prime) : padicNorm p (w p) < 1 := by
  rw [w_norm hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem w_sq (p : ℕ) : w p ^ 2 = (p:ℚ)^2 := by
  rw [w,mul_pow,←pow_mul,mul_comm _ 2,pow_mul]
  norm_num

def Safe (x : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    (∀ a < m p, padicNorm p (coeff a x) ≤ 1) ∧
    (∀ a < 2*m p, padicNorm p (w p * coeff a x) ≤ 1)

def AtBlock (k : ℕ) (x a : ℚ⟦X⟧) : Prop :=
  ∀ n, Tracks (fun p => (w p)^k * coeff (k*m p+n) x) (coeff n a)

structure First (x a : ℚ⟦X⟧) : Prop where
  safe : Safe x
  val : AtBlock 1 x a

structure Both (x a b : ℚ⟦X⟧) : Prop extends First x a where
  second : AtBlock 2 x b

variable {x y a b c d : ℚ⟦X⟧} {p : ℕ}

theorem Safe.add (hx : Safe x) (hy : Safe y) : Safe (x+y) := by
  filter_upwards [hx,hy] with p h₁ h₂ hp
  let : Fact p.Prime := ⟨hp⟩
  constructor <;> intro n hn <;> rw [map_add]
  · exact padicNorm.nonarchimedean.trans (max_le ((h₁ hp).1 n hn) ((h₂ hp).1 n hn))
  · rw [mul_add]
    exact padicNorm.nonarchimedean.trans (max_le ((h₁ hp).2 n hn) ((h₂ hp).2 n hn))

theorem Safe.mul (hx : Safe x) (hy : Safe y) : Safe (x*y) := by
  filter_upwards [hx,hy] with p h₁ h₂ hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n hn
    rw [coeff_mul]
    apply padicNorm.sum_le' _ zero_le_one
    rintro ⟨i,j⟩ h
    have he : i+j = n := mem_antidiagonal.mp h
    rw [padicNorm.mul]
    exact mul_le_one₀ ((h₁ hp).1 i (by omega)) (padicNorm.nonneg _) ((h₂ hp).1 j (by omega))
  · intro n hn
    rw [coeff_mul,Finset.mul_sum]
    apply padicNorm.sum_le' _ zero_le_one
    rintro ⟨i,j⟩ h
    have he : i+j = n := mem_antidiagonal.mp h
    by_cases hi : i < m p
    · rw [mul_left_comm,padicNorm.mul]
      exact mul_le_one₀ ((h₁ hp).1 i hi) (padicNorm.nonneg _) ((h₂ hp).2 j (by omega))
    · rw [← mul_assoc,padicNorm.mul]
      exact mul_le_one₀ ((h₁ hp).2 i (by omega)) (padicNorm.nonneg _) ((h₂ hp).1 j (by omega))

theorem AtBlock.add {k : ℕ} (hx : AtBlock k x a) (hy : AtBlock k y b) :
    AtBlock k (x+y) (a+b) := by
  intro n
  simp only [map_add,mul_add]
  exact (hx n).add (hy n)

theorem AtBlock.zero {k : ℕ} (h : AtBlock k 0 a) : a = 0 := by
  ext n
  exact (h n).zero_of_eventually_zero (by simp)

theorem First.add (h : First x a) (g : First y b) : First (x+y) (a+b) :=
  ⟨h.safe.add g.safe,h.val.add g.val⟩

theorem Both.add (h : Both x a b) (g : Both y c d) : Both (x+y) (a+c) (b+d) :=
  ⟨h.toFirst.add g.toFirst,h.second.add g.second⟩

theorem small_mul (hp : p.Prime) {u v : ℚ}
    (hu : padicNorm p u ≤ 1) (hv : padicNorm p v ≤ 1) :
    padicNorm p (w p * (u*v)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicNorm.mul,padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) (mul_le_one₀ hu (padicNorm.nonneg _) hv)).trans_lt
    (w_small hp)

theorem close_mul (hp : p.Prime) {u v z t : ℚ}
    (hu : padicNorm p (u-z) < 1) (hv : padicNorm p (v-t) < 1)
    (hz : padicNorm p z ≤ 1) (ht : padicNorm p v ≤ 1) :
    padicNorm p (u*v - z*t) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [show u*v-z*t = (u-z)*v+z*(v-t) by ring]
  apply lt_of_le_of_lt padicNorm.nonarchimedean
  rw [padicNorm.mul,padicNorm.mul]
  exact max_lt ((mul_le_of_le_one_right (padicNorm.nonneg _) ht).trans_lt hu)
    ((mul_le_of_le_one_left (padicNorm.nonneg _) hz).trans_lt hv)

theorem AtBlock.near {k : ℕ} (hx : AtBlock k x a) (d : ℕ) :
    ∀ᶠ p in atTop, Nat.Prime p → ∀ i ≤ d,
      padicNorm p (w p^k * coeff (k*m p+i) x - coeff i a) < 1 ∧
      padicNorm p (coeff i a) ≤ 1 ∧ padicNorm p (w p^k * coeff (k*m p+i) x) ≤ 1 := by
  have H := (eventually_all_finset (range (d+1))).mpr (fun i _ =>
    (hx i).and (((Tracks.const (coeff i a)).integral).and (hx i).integral))
  filter_upwards [H] with p h hp i hi
  obtain ⟨h₁,h₂,h₃⟩ := h i (mem_range_succ_iff.mpr hi)
  exact ⟨h₁ hp,h₂ hp,h₃ hp⟩

theorem close_right (hp : p.Prime) {u z v : ℚ} (hu : padicNorm p (u-z) < 1)
    (hv : padicNorm p v ≤ 1) : padicNorm p (u*v-z*v) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← sub_mul,padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) hv).trans_lt hu

end
end BinomialPowerSums.HalfBlocks
