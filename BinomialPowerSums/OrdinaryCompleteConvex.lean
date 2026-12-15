import BinomialPowerSums.OrdinaryCompleteNormalize

/-!
# Strict convexity of the normalized second coefficient

The first differences of the second coefficient strictly increase
for positive exponents. This rules out the vanishing of the minor for
every ordered triple, without enumeration.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

noncomputable section

def increment (n : ℕ) : ℚ := bend (n+1) - bend n

theorem increment_lt_succ (n : ℕ) (hn : 0 < n) : increment n < increment (n+1) := by
  have h : increment (n+1) - increment n =
      ((2:ℚ)^n * ((n:ℚ)^2 + n + 2) - 2) /
        (((n:ℚ)+1)*(n+2)*(n+3)) := by
    unfold increment bend
    push_cast
    rw [pow_succ,pow_succ]
    field_simp
    ring
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hb : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
  apply sub_pos.mp
  rw [h]
  apply div_pos _ (by positivity)
  have hmul := le_mul_of_one_le_left (show (0:ℚ) ≤ (n:ℚ)^2 + n + 2 by positivity) hb
  nlinarith

theorem increment_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    increment a ≤ increment b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact ih.trans (increment_lt_succ b (by omega)).le

theorem bend_upper {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    bend b - bend a < ((b:ℚ)-a) * increment b := by
  induction b, hab using Nat.le_induction with
  | base =>
    push_cast
    have h := increment_lt_succ a ha
    rw [increment] at h
    linarith
  | succ b h ih =>
    push_cast
    have hpos : (0:ℚ) < (b:ℚ) + 1 - a := by
      have hle : (a:ℚ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
      linarith
    have hi := mul_lt_mul_of_pos_left (increment_lt_succ b (by omega)) hpos
    have hdef : bend (b+1) = increment b + bend b := by simp [increment]
    rw [hdef]
    linarith

theorem bend_lower {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b:ℚ)-a) * increment a ≤ bend b - bend a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    push_cast
    have hi := increment_mono ha h
    have hdef : bend (b+1) = increment b + bend b := by simp [increment]
    rw [hdef]
    linarith

theorem bend_minor {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ((b:ℚ)-a) * (bend c-bend a) ≠ ((c:ℚ)-a) * (bend b-bend a) := by
  have h₁ : (0:ℚ) < (b:ℚ)-a := sub_pos.mpr (by exact_mod_cast hab)
  have h₂ : (0:ℚ) < (c:ℚ)-b := sub_pos.mpr (by exact_mod_cast hbc)
  have hu := mul_lt_mul_of_pos_left (bend_upper ha hab) h₂
  have hl := mul_le_mul_of_nonneg_left (bend_lower (by omega : 0 < b) hbc.le) h₁.le
  apply ne_of_gt
  linarith

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
