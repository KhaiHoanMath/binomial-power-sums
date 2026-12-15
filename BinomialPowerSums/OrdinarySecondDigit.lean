import BinomialPowerSums.OrdinarySecondDigitLift

/-!
# The full ordinary Lucas correction

For any pair of digits `a,b`, the deformation in row `p a + b`,
after the substitution `t ↦ p t`, is congruent modulo `p²` to the
deformation in row `a` times the ordinary seed in row `b` corrected by
`p a` times the harmonic row. This holds in every degree, including zero.
-/

namespace BinomialPowerSums.Coincident

open PowerSeries Companions Companions.OddBlocks ArithmeticTransfer Filter
noncomputable section

namespace OrdinarySquare

/-- Remove the common denominator after lifting a modular identity.
Multiplication by one extra copy of `D` clears the harmonic coefficient. -/
theorem clear_square {p d : ℕ} (hp : p.Prime)
    {x y h : ℚ} {z u v f : ℤ}
    (hx : (modulus p:ℚ)^d * x = z) (hy : (den p:ℚ)^d * y = u)
    (hh : (den p:ℚ) * h = v)
    (he : (den p:R p)*z = (u:R p)*((den p:R p)*f+(p:R p)*v)) :
    padicNorm p (((p:ℚ)^d * x - y*((f:ℚ)+(p:ℚ)*h)) / p) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : ((p^2:ℕ):ℤ) ∣ (den p:ℤ)*z-u*((den p:ℤ)*f+(p:ℤ)*v) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,sub_eq_zero] using he
  obtain ⟨w,hw⟩ := hdiv
  have hq : (den p:ℚ)*z-u*((den p:ℚ)*f+(p:ℚ)*v) = (p:ℚ)^2*w := by exact_mod_cast hw
  rw [← hx, ← hy, ← hh, ← prime_den hp, Nat.cast_mul, mul_pow] at hq
  have heq : (den p:ℚ)^(d+1) * (((p:ℚ)^d*x - y*((f:ℚ)+(p:ℚ)*h)) / p) =
      ((p:ℤ)*w:ℤ) := by
    have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [pow_succ,← mul_div_assoc,div_eq_iff hpq]
    push_cast
    linear_combination hq
  have hunit : padicNorm p ((den p:ℚ)^(d+1)) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (den p^(d+1))).mpr
      (fun h ↦ den_unit hp (hp.dvd_of_dvd_pow h))
  have hn := (padicNorm.int_lt_one_iff _).mpr (dvd_mul_right (p:ℤ) w)
  rwa [← heq, padicNorm.mul, hunit, one_mul] at hn

end OrdinarySquare

open OrdinarySquare

/-- All ordinary deformation coefficients, with no cutoff on the degree.
The norm bound on the quotient by `p` is the congruence modulo `p²`. -/
theorem ordinary_second_digit_coeff (p a b r d : ℕ) (hp : p.Prime) (ho : 2 < p)
    (ha : a < p) (hb : b < p) (hr : 2 ≤ r) :
    padicNorm p (((p:ℚ)^d * coeff d (ordinarySeries r (p*a+b)) -
      coeff d (ordinarySeries r a) * ((ordinary r b:ℚ)+(p:ℚ)*a*harmonicCorrection r b)) / p) < 1 := by
  obtain ⟨z,hz,hred⟩ := lift_long 1 r d ha hb
  obtain ⟨u,hu,hured⟩ := lift_short 1 r d hp ha
  obtain ⟨v,hv,hvred⟩ := lift_harmonic r hp hb
  have hv' : (den p:ℚ) * (a*harmonicCorrection r b) = ((a:ℤ)*v:ℤ) := by
    rw [mul_left_comm, hv, Int.cast_mul, Int.cast_natCast]
  have h := clear_square hp hz hu hv' (f := (ordinary r b:ℤ)) (by
    rw [hred, ordinary_uniform hp ho hr ha hb, coeff_C_mul, hured, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, hvred]
    ring)
  simpa only [ordinarySeries, Int.cast_natCast, mul_assoc] using h

/-- The second-order congruence for every ordinary companion, including the seed. -/
theorem ordinary_second_digit (p a b r j : ℕ) (hp : p.Prime) (ho : 2 < p)
    (ha : a < p) (hb : b < p) (hr : 2 ≤ r) :
    padicNorm p (((p:ℚ)^(2*j)*ordinaryCompanion r j (p*a+b) -
      ordinaryCompanion r j a * ((ordinary r b:ℚ)+(p:ℚ)*a*harmonicCorrection r b)) / p) < 1 :=
  ordinary_second_digit_coeff p a b r (2*j) hp ho ha hb hr

/-- The first remaining digit after removal of the leading Lucas term. -/
theorem ordinary_next_digit (p a b r j : ℕ) (hp : p.Prime) (ho : 2 < p)
    (ha : a < p) (hb : b < p) (hr : 2 ≤ r) (hj : 0 < j) :
    padicNorm p ((p:ℚ)^(2*j-1)*ordinaryCompanion r j (p*a+b) -
      ordinaryCompanion r j a / p * (ordinary r b:ℚ) -
      ordinaryCompanion r j a * a * harmonicCorrection r b) < 1 := by
  apply lt_of_eq_of_lt _ (ordinary_second_digit p a b r j hp ho ha hb hr)
  congr 1
  have h : (p:ℚ)^(2*j) = (p:ℚ)^(2*j-1)*p := by
    rw [← pow_succ, show 2*j-1+1=2*j by omega]
  rw [h]
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp
  ring

theorem ordinary_next_digit_tracks (a b r j : ℕ) (hr : 2 ≤ r) (hj : 0 < j) :
    Tracks (fun p ↦ (p:ℚ)^(2*j-1)*ordinaryCompanion r j (p*a+b) -
      ordinaryCompanion r j a / p * (ordinary r b:ℚ))
      (ordinaryCompanion r j a * a * harmonicCorrection r b) := by
  filter_upwards [eventually_gt_atTop (a+b+2)] with p h hp
  exact ordinary_next_digit p a b r j hp (by omega) (by omega) (by omega) hr hj

end
end BinomialPowerSums.Coincident
