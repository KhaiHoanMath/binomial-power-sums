import BinomialPowerSums.CompleteMixedHarmonicDigit
import BinomialPowerSums.OrdinarySecondDigitSeparation

/-!
# A logarithmic Euler direction for the normalized harmonic row

For the harmonic quotient H the second digit has the same multiplier
as every normalized companion. Its high-digit factor is 1 + θH, the
Euler derivative of the logarithmic solution log z + H.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset PowerSeries HarmonicDigits OrdinarySquare Companions
  Companions.OddBlocks AperyConstants
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {p a b r : ℕ}

private theorem clear_harmonic (hp : p.Prime) (x y h : ℚ) (z u v : ℤ)
    (hx : (modulus p:ℚ) * x = z) (hy : (den p:ℚ) * y = u) (hh : (den p:ℚ) * h = v)
    (f g a : ℕ)
    (he : (den p:R p)*z = (u:R p)*(den p*f+p*a*v)+p*den p*v*g) :
    padicNorm p (((p:ℚ)*x-y*((f:ℚ)+p*a*h)-p*h*g)/p) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : ((p^2:ℕ):ℤ) ∣ (den p:ℤ)*z-u*((den p:ℤ)*f+(p:ℤ)*a*v)-p*den p*v*g := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,he]
    ring
  obtain ⟨w,hw⟩ := hdiv
  have hq : (den p:ℚ)*z-u*((den p:ℚ)*f+(p:ℚ)*a*v)-p*den p*v*g = (p:ℚ)^2*w := by
    exact_mod_cast hw
  rw [← hx, ← hy, ← hh, ← prime_den hp, Nat.cast_mul] at hq
  have heq : (den p:ℚ)^2 * (((p:ℚ)*x-y*((f:ℚ)+p*a*h)-p*h*g)/p) = ((p:ℤ)*w:ℤ) := by
    have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [← mul_div_assoc,div_eq_iff hpq]
    push_cast
    linear_combination hq
  have hunit : padicNorm p ((den p:ℚ)^2) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (den p^2)).mpr
      (fun h ↦ den_unit hp (hp.dvd_of_dvd_pow h))
  have hn := (padicNorm.int_lt_one_iff _).mpr (dvd_mul_right (p:ℤ) w)
  rwa [← heq, padicNorm.mul, hunit, one_mul] at hn

theorem harmonic_second_digit (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r)
    (ha : a < p) (hb : b < p) :
    padicNorm p (((p:ℚ)*harmonicCorrection r (p*a+b) -
      harmonicCorrection r a * ((ordinary r b:ℚ) + p*a*harmonicCorrection r b) -
      p*harmonicCorrection r b*ordinary r a) / p) < 1 := by
  let z := harmonicRow r (p*a+b) (fun i ↦ ((modulus p/(i+1):ℕ):ℤ))
  let u := harmonicRow r a (fun i ↦ ((den p/(i+1):ℕ):ℤ))
  obtain ⟨v,hv,hv'⟩ := lift_harmonic r hp hb
  have hz : (modulus p:ℚ)*harmonicCorrection r (p*a+b) = z :=
    harmonicRow_clear _ _ _ fun _ hi ↦ succ_dvd_rowLCM (hi.trans_le (digits_le ha hb))
  have hu : (den p:ℚ)*harmonicCorrection r a = u :=
    harmonicRow_clear _ _ _ fun _ hi ↦ den_clears hp (by omega)
  apply clear_harmonic hp _ _ _ _ _ _ hz hu hv
  have hz' : (z:R p) = harmonicRow r (p*a+b) (weights p) := by
    change (z:R p) = harmonicRow r (p*a+b) (fun i ↦ ((modulus p/(i+1):ℕ):R p))
    simpa only [ Int.coe_castRingHom,Int.cast_natCast,z] using
      harmonicRow_map (Int.castRingHom (R p)) r (p*a+b) (fun i ↦ ((modulus p/(i+1):ℕ):ℤ))
  have hu' : (u:R p) = harmonicRow r a (shortWeights p) := by
    change (u:R p) = harmonicRow r a (fun i ↦ ((den p/(i+1):ℕ):R p))
    simpa only [ Int.coe_castRingHom,Int.cast_natCast,u] using
      harmonicRow_map (Int.castRingHom (R p)) r a (fun i ↦ ((den p/(i+1):ℕ):ℤ))
  rw [hz', hu', hv', harmonic_uniform hp ho hr ha hb]
  ring

private theorem harmonic_small (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) :
    Small p (C (p:ℚ)⁻¹ * (C (p:ℚ)*HarmonicDigits.harmonic r -
      low p (seed r)*expand p hp.ne_zero (HarmonicDigits.harmonic r)) -
      low p (HarmonicDigits.harmonic r)*expand p hp.ne_zero
        (euler (HarmonicDigits.harmonic r) + seed r)) := by
  intro n hn
  have ha : n/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hn)
  have hb := Nat.mod_lt n hp.pos
  have hh := harmonic_second_digit hp ho hr ha hb
  rw [Nat.div_add_mod] at hh
  simp only [map_sub,coeff_C_mul,low,coeff_trunc_expand,map_add,mul_add,
    coeff_euler,coeff_harmonic,coeff_seed]
  apply lt_of_eq_of_lt _ hh
  congr 1
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp
  ring

private theorem seed_small (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) :
    Small p (C (p:ℚ)⁻¹ * (seed r - low p (seed r)*expand p hp.ne_zero (seed r)) -
      low p (HarmonicDigits.harmonic r)*expand p hp.ne_zero (euler (seed r))) := by
  intro n hn
  have ha : n/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hn)
  have hb := Nat.mod_lt n hp.pos
  have hh := ordinary_second_digit p (n/p) (n%p) r 0 hp ho ha hb hr
  rw [Nat.div_add_mod,pow_zero,one_mul,ordinaryCompanion_zero,ordinaryCompanion_zero] at hh
  simp only [map_sub,coeff_C_mul,low,coeff_trunc_expand,coeff_euler,coeff_harmonic,coeff_seed]
  apply lt_of_eq_of_lt _ hh
  congr 1
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp
  ring

def logSpeed (r : ℕ) := 1 + euler (normalized r)

theorem harmonic_approx (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) :
    Approx p (C (p:ℚ) * normalized r)
      (expand p hp.ne_zero (normalized r))
      (multiplier r p hp.ne_zero * expand p hp.ne_zero (logSpeed r)) := by
  have hb := expanded hp (normalized r) (fun _ hn ↦ normalized_before _ _ _ hp hn)
  have ht := expanded_euler hp (normalized r) (fun _ hn ↦ normalized_before _ _ _ hp hn)
  have hl : Bounded p (expand p hp.ne_zero (logSpeed r)) := by
    rw [logSpeed,map_add,map_one]
    exact (Bounded.one _).add hp ht
  refine ⟨hb,(bounded_multiplier r hp).mul hp hl,?_⟩
  have hi : Bounded p (HarmonicDigits.inverse r) := fun n _ ↦ inverse_integral _ _ _ hp
  have h := hi.mul_small hp ((harmonic_small hp ho hr).sub hp ((seed_small hp ho hr).mul hp hb))
  rw [← seed_normalized r,euler_mul,map_add,map_add,map_mul,map_mul,map_mul] at h
  convert h using 1
  unfold multiplier logSpeed
  rw [←seed_normalized r]
  rw [map_add,map_one]
  linear_combination (C (p:ℚ)⁻¹ * (expand p hp.ne_zero (normalized r) -
    C (p:ℚ)*normalized r)) * inverse_seed r

theorem Law.harmonic {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ℕ}
    (i : ι) (hr : 2 ≤ e i) :
    Law e 1 (normalized (e i)) (fun j ↦ if j=i then logSpeed (e i) else 0) := by
  filter_upwards [Filter.eventually_gt_atTop 2] with p ho hp
  rw [action,sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos rfl,pow_one]
    exact harmonic_approx hp ho hr
  · intro j _ hj
    rw [if_neg hj,map_zero,mul_zero]

end
end BinomialPowerSums.Coincident.DigitTangent
