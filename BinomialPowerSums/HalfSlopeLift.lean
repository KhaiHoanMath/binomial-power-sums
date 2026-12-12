import BinomialPowerSums.SecondCoefficient
import BinomialPowerSums.ShiftedRows
import Mathlib.NumberTheory.Padics.PadicNorm

/-! # Recovering the linear term in the half-prime expansion

The cleared numerator is known modulo the cube of the prime. Cancelling
one prime from the scaling of the row and one from the difference leaves
a multiple of the prime divided by a unit.
-/

namespace BinomialPowerSums.Companions

open Finset

theorem slope_lift {p n s j : ℕ} (hp : p.Prime) (ho : 2 < p) (hj : 0 < j)
    {z : ℤ} {x : ℚ} (hx : (Nat.lcmUpto (p+1) : ℚ)^(2*j) * x = z)
    (hz : 2 * (z:ZMod (p^3)) = (p:ZMod (p^3)) *
      (-((-1 : ZMod (p^3))^n) * ((s+1 : ℕ) : ZMod (p^3)) *
        ((Nat.lcmUpto (p+1) / p : ℕ) : ZMod (p^3))^(2*j) *
        (halfPrimeCoefficient s j : ZMod (p^3)) * (2 + (s:ZMod (p^3))*p))) :
    padicNorm p (((p:ℚ)^(2*j-1) * x - (-1:ℚ)^n * ((halfPrimeCoefficient s j : ℚ)/2) *
      (-2*((s:ℚ)+1)) * (1 + (p:ℚ)*s/2)) / p) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let D := Nat.lcmUpto (p+1) / p
  have hpD : p * D = Nat.lcmUpto (p+1) := Nat.mul_div_cancel' (Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+1)))
  have hD : ¬p ∣ D := by
    have h := primePower_lcm_unit (a := 1) (N := p+1) hp (by simp) (by
      rw [show 1+1=2 by rfl]; nlinarith)
    rwa [pow_one] at h
  have hd : ((p^3:ℕ) : ℤ) ∣ 2*z - (p:ℤ) * (-((-1:ℤ)^n) * ((s+1:ℕ):ℤ) *
      (D:ℤ)^(2*j) * halfPrimeCoefficient s j * (2 + (s:ℤ)*p)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
      Int.cast_neg,Int.cast_one,Int.cast_add,sub_eq_zero] using hz
  obtain ⟨u,hu⟩ := hd
  have hq := congrArg (Int.castRingHom ℚ) hu
  simp only [Int.coe_castRingHom] at hq
  push_cast at hq
  have he : (2:ℚ)*(D:ℚ)^(2*j) * (((p:ℚ)^(2*j-1) * x -
      (-1:ℚ)^n * ((halfPrimeCoefficient s j : ℚ)/2) * (-2*((s:ℚ)+1)) *
        (1 + (p:ℚ)*s/2)) / p) = ((p:ℤ)*u:ℤ) := by
    have hp0 : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [← mul_div_assoc, div_eq_iff hp0]
    apply mul_left_cancel₀ hp0
    rw [← hx, ← hpD, Nat.cast_mul, mul_pow,
      show (p:ℚ)^(2*j) = (p:ℚ)^(2*j-1)*p by rw [← pow_succ, show 2*j-1+1=2*j by omega]] at hq
    push_cast
    linear_combination hq
  have hh : ¬ p ∣ 2*D^(2*j) := by
    intro hh
    rcases hp.dvd_mul.mp hh with h2|hd'
    · exact ho.not_ge (Nat.le_of_dvd (by decide) h2)
    · exact hD (hp.dvd_of_dvd_pow hd')
  have hunit : padicNorm p (2*(D:ℚ)^(2*j)) = 1 := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (padicNorm.nat_eq_one_iff _).mpr hh
  have hn := (padicNorm.int_lt_one_iff _).mpr (dvd_mul_right (p:ℤ) u)
  rwa [← he,padicNorm.mul,hunit,one_mul] at hn

end BinomialPowerSums.Companions
