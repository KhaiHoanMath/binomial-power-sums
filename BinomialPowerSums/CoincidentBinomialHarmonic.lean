import BinomialPowerSums.CoincidentHarmonicComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The strict logarithmic bound for the actual harmonic coefficients

The exponent-one harmonic numerator has an elementary first-order
recurrence. Its normalized value is a strict partial sum of log 2.
The finite comparison then applies to every positive binomial exponent.
-/

namespace BinomialPowerSums.Coincident.HarmonicRank
open Finset Companions
noncomputable section

private theorem binomial_reciprocal_sum (n : ℕ) :
    (∑ k ∈ range (n+1),(n.choose k:ℚ)*((k+1:ℕ):ℚ)⁻¹) =
      ((2:ℚ)^(n+1)-1)/((n+1:ℕ):ℚ) := by
  have hn : ((n+1:ℕ):ℚ) ≠ 0 := by positivity
  apply (mul_right_inj' hn).mp
  rw [mul_div_cancel₀ _ hn,mul_sum]
  have he (k : ℕ) : ((n+1:ℕ):ℚ)*((n.choose k:ℚ)*((k+1:ℕ):ℚ)⁻¹) =
      ((n+1).choose (k+1):ℚ) := by
    have h := congrArg (fun x : ℕ ↦ (x:ℚ)) (Nat.add_one_mul_choose_eq n k)
    push_cast at h
    have hk : (k:ℚ)+1 ≠ 0 := by positivity
    push_cast
    calc
      ((n:ℚ)+1)*((n.choose k:ℚ)*((k:ℚ)+1)⁻¹) =
          (((n:ℚ)+1)*(n.choose k:ℚ))*((k:ℚ)+1)⁻¹ := by ring
      _ = (((n+1).choose (k+1):ℚ)*((k:ℚ)+1))*((k:ℚ)+1)⁻¹ := by rw [h]
      _ = _ := by rw [mul_assoc,mul_inv_cancel₀ hk,mul_one]
  simp_rw [he]
  have hsum := congrArg (fun x : ℕ ↦ (x:ℚ)) (Nat.sum_range_choose (n+1))
  push_cast at hsum
  rw [sum_range_succ'] at hsum
  simp only [Nat.choose_zero_right,Nat.cast_one] at hsum
  linarith

theorem raw_one_recurrence (n : ℕ) :
    raw 1 (n+1)=2*raw 1 n+((n+1:ℕ):ℚ)⁻¹ := by
  have h := sum_choose_succ_mul
    (fun k _ ↦ _root_.harmonic (n+1)-_root_.harmonic k : ℕ → ℕ → ℚ) n
  have hraw (m : ℕ) : raw 1 m =
      ∑ k ∈ range (m+1),(m.choose k:ℚ)*(_root_.harmonic m-_root_.harmonic k) := by
    simp only [raw,pow_one]
    rfl
  rw [hraw (n+1),hraw n]
  change (∑ k ∈ range (n+2),((n+1).choose k:ℚ)*
    (_root_.harmonic (n+1)-_root_.harmonic k)) = _
  rw [h]
  have hfirst (k : ℕ) : (n.choose k:ℚ)*(_root_.harmonic (n+1)-_root_.harmonic k) =
      (n.choose k:ℚ)*(_root_.harmonic n-_root_.harmonic k)+
        (n.choose k:ℚ)*((n+1:ℕ):ℚ)⁻¹ := by rw [harmonic_succ]; ring
  have hsecond (k : ℕ) : (n.choose k:ℚ)*(_root_.harmonic (n+1)-_root_.harmonic (k+1)) =
      (n.choose k:ℚ)*(_root_.harmonic n-_root_.harmonic k)+
        (n.choose k:ℚ)*((n+1:ℕ):ℚ)⁻¹-
        (n.choose k:ℚ)*((k+1:ℕ):ℚ)⁻¹ := by rw [harmonic_succ,harmonic_succ]; ring
  simp_rw [hfirst,hsecond]
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [binomial_reciprocal_sum]
  have hs : (∑ k ∈ range (n+1),(n.choose k:ℚ))=(2:ℚ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  have hs' : (∑ k ∈ range (n+1),(n.choose k:ℚ)*((n+1:ℕ):ℚ)⁻¹) =
      (2:ℚ)^n*((n+1:ℕ):ℚ)⁻¹ := by rw [← sum_mul,hs]
  simp only [hs',pow_succ]
  have hn : ((n+1:ℕ):ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem raw_one_ratio (n : ℕ) :
    raw 1 n/(2:ℚ)^n = ∑ k ∈ range n,(1/2:ℚ)^(k+1)/((k+1:ℕ):ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [raw_one_recurrence,sum_range_succ,← ih]
    have hn : ((n+1:ℕ):ℚ) ≠ 0 := by positivity
    have hp : (2:ℚ)^n ≠ 0 := by positivity
    rw [pow_succ,div_pow]
    norm_num only [one_pow]
    field_simp
    ring

theorem raw_one_mean_lt_log_two (n : ℕ) :
    (raw 1 n:ℝ)/(ordinary 1 n:ℝ) < Real.log 2 := by
  rw [ordinary_one,Nat.cast_pow,Nat.cast_ofNat]
  have he := congrArg (fun x : ℚ ↦ (x:ℝ)) (raw_one_ratio n)
  push_cast at he
  rw [he]
  have hs : HasSum (fun k : ℕ ↦ (1/2:ℝ)^(k+1)/(k+1)) (Real.log 2) := by
    convert Real.hasSum_pow_div_log_of_abs_lt_one (x := (1/2:ℝ)) (by norm_num) using 1
    rw [show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv,neg_neg]
  have hle := hs.summable.sum_le_tsum (range (n+1)) (fun k _ ↦ by positivity)
  rw [hs.tsum_eq,sum_range_succ] at hle
  have hp : (0:ℝ) < (1/2:ℝ)^(n+1)/(n+1) := by positivity
  linarith

/-- Every actual normalized harmonic coefficient lies strictly below
log 2, uniformly in its row index and every positive exponent. -/
theorem raw_mean_lt_log_two (r n : ℕ) (hr : 1 ≤ r) :
    (raw r n:ℝ)/(ordinary r n:ℝ) < Real.log 2 := by
  have hp : (0:ℝ) < ordinary r n := by exact_mod_cast ordinary_pos r n
  have h₁ : (0:ℝ) < ordinary 1 n := by exact_mod_cast ordinary_pos 1 n
  apply lt_of_le_of_lt _ (raw_one_mean_lt_log_two n)
  apply (div_le_div_iff₀ hp h₁).mpr
  exact_mod_cast raw_mean_le_binomial r n hr

end
end BinomialPowerSums.Coincident.HarmonicRank
