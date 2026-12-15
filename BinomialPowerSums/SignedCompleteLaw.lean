import BinomialPowerSums.OrdinarySecondDigitField
import BinomialPowerSums.SignedFreedomResponse
import BinomialPowerSums.SignedFreedomLogRank
import BinomialPowerSums.SignedFreedomRank

/-!
# The two directions of a signed row

The deformation parameter has degree `d` and the row index still counts
both parities. Normalize by the signed seed before returning to the
recurrence variable. The first correction has a logarithmic derivative
term and a centered marked insertion. We retain both independently,
even when many different deformation degrees occur at one exponent.
-/

namespace BinomialPowerSums.SignedComplete

open PowerSeries Finset Filter Companions Coincident DigitTangent SignedHarmonicDigits
  SignedFreedom SignedFreedom.Digits AperyConstants
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 600000

variable {p s : ℕ}

def value (s d : ℕ) := S (s+1) d * inverse s

def marked (s d : ℕ) := (M (s+1) d - M (s+1) 0 * value s d) * inverse s

theorem seed_value (s d : ℕ) : seed s * value s d = S (s+1) d := by
  rw [value,mul_left_comm,seed_inverse,mul_one]

theorem seed_marked (s d : ℕ) :
    M (s+1) d = seed s * marked s d + M (s+1) 0 * value s d := by
  rw [marked,mul_left_comm,seed_inverse,mul_one,sub_add_cancel]

theorem S_seed (s : ℕ) : S (s+1) 0 = seed s := by
  ext n
  rw [coeff_S_zero,coeff_seed]

/-- Multipliers, with all carries included. -/
def factor (s p : ℕ) (hp : p ≠ 0) (f : ℚ⟦X⟧) :=
  inverse s * (low p f * expand p hp (seed s))

def profile (s : ℕ) (k : Bool) :=
  if k then mk (oddH (s+1)) else mk (evenH (s+1))

theorem factor_coeff (s : ℕ) (hp : p.Prime) (f : ℚ⟦X⟧) {b : ℕ} (hb : b < p) :
    coeff b (factor s p hp.ne_zero f) = coeff b (inverse s * f) := by
  have he := first_block (a:=0) hp hb (inverse s * low p f) (seed s) (by simp)
  rw [mul_zero,zero_add,←S_seed,S_at_zero,if_pos rfl,mul_one,S_seed] at he
  rw [factor,← mul_assoc,he,coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro z hz
  have := mem_antidiagonal.mp hz
  rw [low,Polynomial.coeff_coe,coeff_trunc,if_pos (by omega : z.2 < p)]

theorem before (s d : ℕ) (hp : p.Prime) (n : ℕ) (hn : n < p) :
    padicNorm p (coeff n (value s d)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [value,coeff_mul]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨i,j⟩ hij
  have he : i+j=n := mem_antidiagonal.mp hij
  rw [padicNorm.mul]
  exact mul_le_one₀ (raw_bound hp _ _ i (by omega)) (padicNorm.nonneg _)
    (inverse_integral _ _ _ hp)

theorem corrected (hp : p.Prime) (ho : 2 < p) (hs : 1 ≤ s) (d : ℕ) :
    Approx p (C ((p:ℚ)^d)*value s d)
      (expand p hp.ne_zero (value s d))
      (factor s p hp.ne_zero (profile s false) * expand p hp.ne_zero (euler (value s d)) +
        factor s p hp.ne_zero (profile s true) * expand p hp.ne_zero (marked s d)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hb := expanded hp _ (before s d hp)
  have hs' := signed_approx hp ho (by omega : 2 ≤ s+1) 0
  rw [pow_zero,map_one,one_mul,S_seed] at hs'
  have hi : Bounded p (inverse s) := fun n _ ↦ inverse_integral _ _ _ hp
  have h₁ := signed_approx hp ho (by omega : 2 ≤ s+1) d
  have he : factor s p hp.ne_zero (profile s false) * expand p hp.ne_zero (euler (value s d)) +
        factor s p hp.ne_zero (profile s true) * expand p hp.ne_zero (marked s d) =
      inverse s * ((evenLow p (s+1) * expand p hp.ne_zero (euler (S (s+1) d)) +
        oddLow p (s+1) * expand p hp.ne_zero (M (s+1) d)) -
        (evenLow p (s+1) * expand p hp.ne_zero (euler (seed s)) +
        oddLow p (s+1) * expand p hp.ne_zero (M (s+1) 0)) *
          expand p hp.ne_zero (value s d)) := by
    rw [← seed_value s d,euler_mul,seed_marked s d]
    simp only [factor,profile,if_true,Bool.false_eq_true,if_false,evenLow,oddLow,map_mul,map_add]
    ring
  rw [he]
  refine ⟨hb,hi.mul hp ?_,?_⟩
  · intro n hn
    rw [map_sub]
    exact padicNorm.sub.trans (max_le (h₁.tangent n hn) ((hs'.tangent.mul hp hb) n hn))
  · have h := hi.mul_small hp (h₁.error.sub hp (hs'.error.mul hp hb))
    rw [← seed_value s d] at h ⊢
    rw [map_mul] at h
    convert h using 1
    linear_combination (C (p:ℚ)⁻¹ * (expand p hp.ne_zero (value s d) -
      C ((p:ℚ)^d)*value s d)) * inverse_seed s

end
end BinomialPowerSums.SignedComplete
