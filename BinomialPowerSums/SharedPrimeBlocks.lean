import BinomialPowerSums.SharedPrimeSeparation
import BinomialPowerSums.Lucas
import BinomialPowerSums.PrimeJetIndependence

/-!
# Cancellation of a common prime block

Write `F s` and `U s j` for the seed and degree-`2*j` companion of
ordinary exponent `s+1`. In degree at most `2*p`, the reduction of
`(2*p)^(2*j) * U s j` consists of a translated multiple of the seed and
a single endpoint correction. Cross multiplication by the two seeds
therefore cancels all coefficients of order less than `2*p`. The
coefficient in degree `2*p` is the determinant of the two residues.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open Companions PowerSeries Finset Filter
open scoped PowerSeries

noncomputable section

def F (s : ℕ) : ℚ⟦X⟧ := mk (fun n ↦ (ordinary (s+1) n : ℚ))

def U (s j : ℕ) : ℚ⟦X⟧ := mk (ordinaryCompanion (s+1) j)

/-- Combination which cancels the leading order of the first prime block. -/
def W (s t j : ℕ) : ℚ⟦X⟧ :=
  C (first s j : ℚ) * (F s * U t j) - C (first t j : ℚ) * (F t * U s j)

/-- The second residue after removing the translated seed. -/
def correction (s j : ℕ) : ℚ := (second s j : ℚ) - 2 * (first s j : ℚ)

/-- Difference between the scaled row and its two-block reduction. -/
def error (s j p : ℕ) : ℚ⟦X⟧ :=
  C ((2*(p:ℚ))^(2*j)) * U s j -
    (C (first s j : ℚ) * (X^p * F s) + C (correction s j) * X^(2*p))

variable {p n j : ℕ}

theorem before (s j : ℕ) (hp : p.Prime) (hn : n < p) :
    denExponent p (coeff n (U s j)) = 0 := by
  rw [U, coeff_mk]
  have hd : (ordinaryCompanion (s+1) j n).den ∣ Nat.lcmUpto n ^ (2*j) := by
    apply den_dvd_of_clear
    simpa using ordinaryCompanion_integral (s+1) j n
  have hu := ord_mono (Rat.den_nz _) (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)) hd p
  exact Nat.eq_zero_of_le_zero (hu.trans_eq (by
    simp [Nat.factorization_pow, Nat.factorization_lcmUpto n hp, Nat.log_of_lt hn]))

private theorem norm_le_den_power {p : ℕ} (hp : p.Prime) (x : ℚ) :
    padicNorm p x ≤ (p:ℚ)^(denExponent p x) := by
  by_cases hx : x=0
  · subst x; simp [denExponent]
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast, denExponent,
    Nat.factorization_def _ hp, padicValRat_def]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

private theorem norm_eq_den_power {p : ℕ} (hp : p.Prime) (x : ℚ)
    (hd : 0 < denExponent p x) :
    padicNorm p x = (p:ℚ)^(denExponent p x) := by
  have hx : x≠0 := by rintro rfl; simp [denExponent] at hd
  have hv : p ∣ x.den := by
    simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization x.den_nz).mpr (show 1 ≤ denExponent p x from hd)
  have hnum : ¬ p ∣ x.num.natAbs := by
    intro h
    have hg := Nat.dvd_gcd h hv
    rw [x.reduced] at hg
    exact hp.not_dvd_one hg
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast, denExponent,
    Nat.factorization_def _ hp, padicValRat_def, padicValInt,
    ← Nat.factorization_def _ hp, Nat.factorization_eq_zero_of_not_dvd hnum]
  simp

theorem scale_lt (hp : p.Prime) (ho : 2 < p) (hj : 0 < j) (x : ℚ) :
    padicNorm p ((2*(p:ℚ))^(2*j)*x) < 1 ↔ denExponent p x < 2*j := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : padicNorm p 2 = 1 := by
    have hd : ¬ p ∣ 2 := fun h ↦ ho.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h)
    simpa using (padicNorm.nat_eq_one_iff 2).mpr hd
  have hpow (u : ℕ) : padicNorm p ((2*(p:ℚ))^u) = ((p:ℚ)^u)⁻¹ := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ, padicNorm.mul, ih, padicNorm.mul, h2, padicNorm.padicNorm_p_of_prime,
        one_mul, pow_succ, mul_inv]
  have hq : 1 < (p:ℚ) := by exact_mod_cast hp.one_lt
  rw [padicNorm.mul, hpow, inv_mul_lt_iff₀ (by positivity), mul_one]
  constructor
  · intro h
    by_contra! hge
    rw [norm_eq_den_power hp x (by omega)] at h
    exact h.not_ge (pow_le_pow_right₀ hq.le hge)
  · intro h
    exact (norm_le_den_power hp x).trans_lt (pow_lt_pow_right₀ hq h)

private theorem first_block (s j b : ℕ) (hp : p.Prime) (hb : b < p) :
    padicNorm p ((2*(p:ℚ))^(2*j) * ordinaryCompanion (s+1) j (p+b) -
      (first s j : ℚ) * (ordinary (s+1) b : ℚ)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := ordinaryCompanion_shifted_primePower p 1 b s j hp (by simpa using hb)
  rw [pow_one] at h
  have h' : padicNorm p ((↑(2^(2*j) : ℕ) : ℚ) *
      ((p:ℚ)^(2*j) * ordinaryCompanion (s+1) j (p+b) -
        ((2*(s+2*j).choose s * ordinary (s+1) b : ℕ) : ℚ))) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt h
  simpa only [first, Nat.cast_mul, Nat.cast_pow, mul_sub, ← mul_assoc, mul_pow,
    Nat.cast_ofNat] using h'

private theorem endpoint (s j : ℕ) (hp : p.Prime) (ho : 2 < p) :
    padicNorm p ((2*(p:ℚ))^(2*j) * ordinaryCompanion (s+1) j (2*p) -
      ((first s j : ℚ) * ordinary (s+1) p + correction s j)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := ordinaryCompanion_twice_prime p s j hp ho
  rw [second_eq, Int.cast_natCast] at h
  have hl : padicNorm p ((ordinary (s+1) p : ℚ) - 2) < 1 := by
    have hc : (ordinary (s+1) p : ZMod p) = 2 := by
      simpa using ordinary_lucas hp (Nat.succ_pos s) 1 0 hp.pos
    have hd : (p:ℤ) ∣ (ordinary (s+1) p : ℤ) - 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hc]
    simpa using (padicNorm.int_lt_one_iff _).mpr hd
  have he : padicNorm p ((first s j : ℚ) * ((ordinary (s+1) p : ℚ) - 2)) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt hl
  convert (padicNorm.sub.trans_lt (max_lt h he)) using 1
  congr 1
  unfold correction
  ring

theorem error_small (s : ℕ) (hp : p.Prime) (ho : 2 < p) (hj : 0 < j) (hn : n ≤ 2*p) :
    padicNorm p (coeff n (error s j p)) < 1 := by
  rw [error, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_pow]
  by_cases hn' : n < p
  · rw [if_neg hn'.not_ge, if_neg (by omega), mul_zero, mul_zero, add_zero, sub_zero,
      scale_lt hp ho hj, before s j hp hn']
    omega
  rw [if_pos (by omega), U, F, coeff_mk, coeff_mk]
  rcases hn.eq_or_lt with rfl | hlt
  · rw [if_pos rfl, mul_one, show 2*p-p = p by omega]
    exact endpoint s j hp ho
  · rw [if_neg hlt.ne, mul_zero, add_zero]
    have h := first_block s j (n-p) hp (by omega)
    rwa [Nat.add_sub_of_le (by omega : p ≤ n)] at h

private theorem product_small (s t : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hj : 0 < j) (hn : n ≤ 2*p) :
    padicNorm p (coeff n (C (first s j : ℚ) * (F s * error t j p))) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [coeff_C_mul, padicNorm.mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _))
  rw [coeff_mul]
  apply padicNorm.sum_lt' _ zero_lt_one
  rintro ⟨a,b⟩ hab
  have he : a+b = n := mem_antidiagonal.mp hab
  simp only [F, coeff_mk, padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt
    (error_small t hp ho hj (by omega))

/-- The determinant of the two rescaled rows, over the integers. -/
def det (s t j : ℕ) : ℤ := (first s j : ℤ) * second t j - (first t j : ℤ) * second s j

theorem det_pos {s t : ℕ} (hst : s < t) (j : ℕ) : 0 < det s t j := by
  apply sub_pos.mpr
  exact_mod_cast separation hst j

private theorem cross (s t : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hj : 0 < j) (hn : n ≤ 2*p) :
    padicNorm p ((2*(p:ℚ))^(2*j) * coeff n (W s t j) -
      (if 2*p ≤ n then (det s t j : ℚ) else 0)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let D := C (first s j : ℚ) * (C (correction t j) * F s) -
    C (first t j : ℚ) * (C (correction s j) * F t)
  have h : C ((2*(p:ℚ))^(2*j)) * W s t j - X^(2*p) * D =
      C (first s j : ℚ) * (F s * error t j p) - C (first t j : ℚ) * (F t * error s j p) := by
    unfold W D error
    ring
  have hD : coeff 0 D = (det s t j : ℚ) := by
    unfold D F det
    simp only [map_sub, coeff_C_mul, coeff_mk, ordinary_zero]
    unfold correction
    push_cast
    ring
  have h' : padicNorm p (coeff n (C ((2*(p:ℚ))^(2*j)) * W s t j - X^(2*p) * D)) < 1 := by
    rw [h, map_sub]
    exact padicNorm.sub.trans_lt (max_lt (product_small s t hp ho hj hn)
      (product_small t s hp ho hj hn))
  rwa [map_sub, coeff_C_mul, coeff_X_pow_mul', Nat.sub_eq_zero_of_le hn, hD] at h'

private theorem product_before (s t j : ℕ) (hp : p.Prime) (hn : n < p) :
    denExponent p (coeff n (C (first s j : ℚ) * (F s * U t j))) = 0 := by
  rw [coeff_C_mul]
  apply Nat.eq_zero_of_le_zero
  apply (den_mul p _ _).trans
  simp only [denExponent, Rat.den_natCast, Nat.factorization_one, Finsupp.zero_apply, zero_add]
  rw [coeff_mul]
  apply den_sum
  rintro ⟨a,b⟩ hab
  have he : a+b = n := mem_antidiagonal.mp hab
  apply (den_mul p _ _).trans
  rw [before t j hp (show b < p by omega)]
  simp [F, denExponent]

theorem W_before (s t j : ℕ) (hp : p.Prime) (hn : n < p) :
    denExponent p (coeff n (W s t j)) = 0 := by
  rw [W, map_sub, sub_eq_add_neg]
  apply Nat.eq_zero_of_le_zero
  apply (den_add p _ _).trans
  rw [product_before s t j hp hn]
  have h := product_before t s j hp hn
  simp [denExponent] at h ⊢
  exact h

/-- At every index before `2*p`, the exponent is strictly smaller than
the weight, including the full range starting at `p`. -/
theorem W_drop (s t : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hj : 0 < j) (hn : n < 2*p) :
    denExponent p (coeff n (W s t j)) < 2*j := by
  have h := cross s t hp ho hj hn.le
  rwa [if_neg hn.not_ge, sub_zero, scale_lt hp ho hj] at h

/-- A denominator divisible by `p` must occur by index `2*p` for large primes. -/
theorem W_peak {s t : ℕ} (hst : s < t) (hp : p.Prime) (ho : 2 < p) (hj : 0 < j)
    (hlarge : (det s t j).natAbs < p) :
    2*j ≤ denExponent p (coeff (2*p) (W s t j)) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := cross s t hp ho hj (le_refl (2*p))
  rw [if_pos le_rfl] at h
  by_contra! hsmall
  rw [← scale_lt hp ho hj] at hsmall
  have hd := padicNorm.sub.trans_lt (max_lt hsmall h)
  rw [sub_sub_cancel, padicNorm.int_lt_one_iff] at hd
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hd'
  exact hlarge.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (det_pos hst j).ne') hd')

end

end BinomialPowerSums.PrimeJet.SharedPrime
