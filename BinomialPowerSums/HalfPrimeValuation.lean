import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # The one-power loss in a reduced denominator -/

namespace BinomialPowerSums.Companions

/-- A congruence to `p u` modulo `p²`, with `u` nonzero modulo `p`, gives
exactly one factor of `p` in the integer being reduced. -/
theorem dvd_once_of_residue_square {p : ℕ} (hp : p.Prime) {z : ℤ} {u : ZMod (p^2)}
    (h : (z : ZMod (p^2)) = (p : ZMod (p^2)) * u)
    (hu : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) u ≠ 0) :
    (p:ℤ) ∣ z ∧ ¬(p:ℤ)^2 ∣ z := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
  have ha : ¬(p:ℤ) ∣ a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hu
  have hr : (((p:ℤ)*a : ℤ) : ZMod (p^2)) = z := by simpa using h.symm
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hr
  push_cast at hd
  obtain ⟨k, hk⟩ := hd
  have hz : z = (p:ℤ)*(a + p*k) := by linear_combination hk
  refine ⟨⟨_, hz⟩, ?_⟩
  rintro ⟨q, hq⟩
  have hc : (p:ℤ)*(a+p*k) = p*(p*q) := by rw [← hz, hq]; ring
  have hh := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) hc
  exact ha ⟨q-k, by linear_combination hh⟩

/-- If `M` contains exactly one `p` and the cleared numerator contains
exactly one `p`, reducing the fraction removes precisely one power. -/
theorem den_factorization_of_scaled_once {M p d : ℕ} (hp : p.Prime)
    (hM : 0 < M) (hMp : M.factorization p = 1) (hd : 0 < d) {z : ℤ} {x : ℚ}
    (hx : (M:ℚ)^d * x = z) (hz : (p:ℤ) ∣ z) (hz2 : ¬(p:ℤ)^2 ∣ z) :
    x.den.factorization p = d - 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; exact hz2 (dvd_zero _)
  have hx0 : x ≠ 0 := by intro h; apply hz0; exact_mod_cast (by simpa [h] using hx.symm : (z:ℚ) = 0)
  have hnum0 : x.num.natAbs ≠ 0 := by simpa using hx0
  have hz0' : z.natAbs ≠ 0 := by simpa using hz0
  have hd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hnd : x * x.den = x.num := (eq_div_iff hd0).mp x.num_div_den.symm
  have hq : (M:ℚ)^d * x.num = (z:ℚ) * x.den := by rw [← hnd, ← mul_assoc, hx]
  have hi : (M:ℤ)^d * x.num = z * x.den := by exact_mod_cast hq
  have hn : M^d * x.num.natAbs = z.natAbs * x.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hi
  have hz1 : z.natAbs.factorization p = 1 := by
    have hl := hp.factorization_pos_of_dvd hz0' (Int.natCast_dvd.mp hz)
    have hhi : ¬p^2 ∣ z.natAbs := by
      intro h
      apply hz2
      exact_mod_cast (Int.natCast_dvd.mpr h : ((p^2 : ℕ):ℤ) ∣ z)
    have hlt := mt (hp.pow_dvd_iff_le_factorization hz0').mpr hhi
    omega
  have hEq := congrArg (fun n : ℕ => n.factorization p) hn
  change (M^d * x.num.natAbs).factorization p = (z.natAbs * x.den).factorization p at hEq
  simp only [Nat.factorization_mul (pow_ne_zero d hM.ne') hnum0,
    Nat.factorization_mul hz0' x.den_ne_zero, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul, hMp, mul_one, hz1] at hEq
  change d + x.num.natAbs.factorization p = 1 + x.den.factorization p at hEq
  by_cases hnum : p ∣ x.num.natAbs
  · have hden : ¬p ∣ x.den := fun hpden => (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hnum, hpden⟩) x.reduced
    have hfu := hp.factorization_pos_of_dvd hnum0 hnum
    have hfv := Nat.factorization_eq_zero_of_not_dvd hden
    omega
  · have hfu := Nat.factorization_eq_zero_of_not_dvd hnum
    omega

end BinomialPowerSums.Companions
