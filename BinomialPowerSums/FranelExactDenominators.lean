import BinomialPowerSums.FranelDenominators
import BinomialPowerSums.FranelQuadraticTrace
import BinomialPowerSums.FranelTraceIntegrality

/-! # Exact finite-prefix denominators of rational Franel solutions

The quadratic trace controls the normalized secondary solution at two.
The previously determined odd-prime exponents then give an exact formula
for the least common denominator of any rational solution on a prefix.
-/

namespace BinomialPowerSums.Franel

open Finset PowerSeries

/-- The localization of the integers at two, as a concrete subring of ℚ. -/
def twoIntegral : Subring ℚ where
  carrier := {x | ¬2 ∣ x.den}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := fun h =>
    (Nat.prime_two.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' {x y} hx hy := fun h =>
    (Nat.prime_two.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy
  neg_mem' {x} hx := by simpa only [Set.mem_ofPred_eq, Rat.neg_den] using hx

@[simp] theorem mem_twoIntegral (x : ℚ) : x ∈ twoIntegral ↔ Odd x.den :=
  Nat.prime_two.coprime_iff_not_dvd.symm.trans Nat.coprime_two_left

theorem inv_natCast_mem_twoIntegral {m : ℕ} (hm : Odd m) : (m:ℚ)⁻¹ ∈ twoIntegral := by
  simpa [Rat.inv_natCast_den, hm.pos.ne'] using hm

/-- An odd leading index has invertible square in the localization at two. -/
private theorem secondary_twoIntegral_odd (n : ℕ) (ho : Odd n)
    (ih : ∀ j < n, secondary j ∈ twoIntegral) : secondary n ∈ twoIntegral := by
  obtain _ | _ | m := n
  · simp
  · simp
  have hk : (((m+2:ℕ):ℚ)⁻¹)^2 ∈ twoIntegral :=
    twoIntegral.pow_mem (inv_natCast_mem_twoIntegral ho) 2
  have hstep := secondary_step m
  have ha : 7*(m:ℚ)^2 + 21*m + 16 ∈ twoIntegral := by
    have hz : ((7*m^2 + 21*m + 16 : ℕ) : ℚ) ∈ twoIntegral := natCast_mem _ _
    push_cast at hz
    exact hz
  have hb : 8*((m:ℚ)+1)^2 ∈ twoIntegral := by
    have hz : ((8*(m+1)^2 : ℕ) : ℚ) ∈ twoIntegral := natCast_mem _ _
    push_cast at hz
    exact hz
  have hnum := twoIntegral.add_mem (twoIntegral.mul_mem ha (ih (m+1) (by omega)))
    (twoIntegral.mul_mem hb (ih m (by omega)))
  have hne : (m:ℚ)+2 ≠ 0 := by positivity
  rw [← hstep] at hnum
  have H := twoIntegral.mul_mem hk hnum
  push_cast at H
  simpa only [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul] using H

/-- Every normalized secondary Franel number is integral at two. -/
theorem secondary_twoIntegral (n : ℕ) : secondary n ∈ twoIntegral := by
  obtain ⟨ha, hj, _, hw, hz⟩ := Quadratic.coordinates_mod_two
  simpa only [secondarySeries, coeff_mk] using
    weighted_trace_integral twoIntegral secondarySeries
    Quadratic.wa Quadratic.wj Quadratic.a Quadratic.j Quadratic.b
    Quadratic.constant_wa Quadratic.constant_wj Quadratic.constant_a
    Quadratic.constant_j Quadratic.constant_b Quadratic.coeff_one_a
    Quadratic.coeff_one_j Quadratic.coeff_one_b (hw.trans hz.symm) (ha.trans hj.symm)
    secondary_quadratic_trace
    (by simpa only [secondarySeries, coeff_mk, secondary_zero] using twoIntegral.zero_mem)
    (by simpa only [secondarySeries, coeff_mk] using secondary_twoIntegral_odd) n

/-- The common denominator of the prefix through N is the square of
the odd part of lcm(1,…,N), also for the empty positive-index prefix at N=0. -/
theorem secondary_commonDenominator_exact (N : ℕ) :
    commonDenominator secondary 0 N = (ordCompl[2] (Nat.lcmUpto N))^2 := by
  let D := commonDenominator secondary 0 N
  have hD : D ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)
  have hodd : ¬2 ∣ D := by
    intro hz
    have hprod : ¬2 ∣ ∏ n ∈ Icc 0 N, (secondary n).den :=
      Nat.prime_two.prime.not_dvd_finsetProd fun n _ => secondary_twoIntegral n
    exact hprod (hz.trans (Finset.lcm_dvd_prod _ _))
  have hM := Nat.ordCompl_pos 2 (Nat.lcmUpto_ne_zero N)
  apply Nat.eq_of_factorization_eq hD (pow_ne_zero 2 hM.ne')
  intro p
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst p
      simpa [Nat.factorization_pow, Nat.factorization_ordCompl] using
        Nat.factorization_eq_zero_of_not_dvd hodd
    · simp [Nat.factorization_pow, Nat.factorization_ordCompl, hp2,
        Nat.factorization_lcmUpto _ hp, D, secondary_commonDenominator_odd_exponent hp hp2]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The exact denominator of every rational Franel solution on 0,…,N
is determined by its two initial coordinates. -/
theorem solution_commonDenominator_exact (u : ℕ → ℚ)
    (hu : ∀ n : ℕ, ((n:ℚ)+2)^2*u (n+2) =
      (7*(n:ℚ)^2+21*n+16)*u (n+1) + 8*((n:ℚ)+1)^2*u n)
    {N : ℕ} (hN : 1 ≤ N) :
    commonDenominator u 0 N = Nat.lcm (u 0).den
      (((u 1-2*u 0)/(((ordCompl[2] (Nat.lcmUpto N))^2 : ℕ) : ℚ)).den) := by
  rw [solution_commonDenominator u hu hN, secondary_commonDenominator_exact]

end BinomialPowerSums.Franel
