import BinomialPowerSums.CompleteMixedSlope
import BinomialPowerSums.CoincidentDigitIndependence

/-!
# The normalized first slope obeys the harmonic digit law

Both differentiated congruences have the same multiplier. Cross
multiplication and two unit cancellations remove it in the full
two-digit window. Linear independence of slopes and logarithmic
corrections therefore suffices for their algebraic independence.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Filter PowerSeries Finset HarmonicDigits AperyConstants PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000

variable {p r : ℕ} {f g : ℚ⟦X⟧}

private theorem cancel (hp : p.Prime) (h : Small p (f*g)) (hb : Bounded p g)
    (h₀ : constantCoeff g = 1) : Small p f := by
  let : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h₁ := h n hn
    rw [coeff_mul,←add_sum_erase _ _ (show (n,0) ∈ antidiagonal n from mem_antidiagonal.mpr (Nat.add_zero n)),
      coeff_zero_eq_constantCoeff_apply,h₀,mul_one] at h₁
    have h₂ : padicNorm p (∑ z ∈ (antidiagonal n).erase (n,0),
        coeff z.1 f * coeff z.2 g) < 1 := by
      apply padicNorm.sum_lt' _ zero_lt_one
      rintro ⟨a,b⟩ hz
      have he : a+b=n := mem_antidiagonal.mp (mem_of_mem_erase hz)
      have ha : a < n := lt_of_le_of_ne (by omega) (fun h' ↦
        (mem_erase.mp hz).1 (Prod.ext h' (by dsimp; omega)))
      rw [padicNorm.mul]
      exact (mul_le_of_le_one_right (padicNorm.nonneg _) (hb _ (by omega))).trans_lt
        (ih a ha (by omega))
    simpa only [add_sub_cancel_right] using padicNorm.sub.trans_lt (max_lt h₁ h₂)

private theorem bounded_log (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) :
    Bounded p (logSpeed r) ∧ Bounded p (expand p hp.ne_zero (logSpeed r)) := by
  have h := expanded_euler hp (normalized r) (fun _ hn ↦ normalized_before _ _ _ hp hn)
  have he : Bounded p (expand p hp.ne_zero (logSpeed r)) := by
    rw [logSpeed,map_add,map_one]
    exact (Bounded.one p).add hp h
  refine ⟨?_, he⟩
  have hm := ((Bounded.one p).add hp ((bounded_multiplier r hp).euler hp)).mul hp he
  simpa only [sub_add_cancel] using (logSpeed_digit hp ho hr).bounded.add hp hm

def firstSlope (r : ℕ) := euler (ratio r 1) * (logSpeed r)⁻¹

theorem firstSlope_eq (r : ℕ) :
    firstSlope r * logSpeed r = euler (ratio r 1) := by
  rw [firstSlope,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [logSpeed_constant]; exact one_ne_zero),
    mul_one]

theorem firstSlope_law (hr : 2 ≤ r) : EventualDigitLaw (firstSlope r) := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  obtain ⟨hb,he⟩ := bounded_log hp ho hr
  have hx := expanded_euler hp (ratio r 1) (fun _ hn ↦ quotient_before hp r 2 hn)
  have h := ((companion_digit hp ho hr).mul hp he).sub hp ((logSpeed_digit hp ho hr).mul hp hx)
  have hv : Small p ((C (p:ℚ) * firstSlope r - expand p hp.ne_zero (firstSlope r)) *
      logSpeed r * expand p hp.ne_zero (logSpeed r)) := by
    rw [←firstSlope_eq r,map_mul] at h
    convert h using 1
    ring
  have hz := cancel hp (cancel hp hv he (by
    rw [←coeff_zero_eq_constantCoeff_apply,← show p*0 = 0 by simp,coeff_expand_mul,
      coeff_zero_eq_constantCoeff_apply,logSpeed_constant])) hb (logSpeed_constant r)
  intro n hn
  have hh := hz _ hn
  rwa [map_sub,coeff_C_mul,coeff_expand] at hh

end
end BinomialPowerSums.Coincident.DigitTangent
