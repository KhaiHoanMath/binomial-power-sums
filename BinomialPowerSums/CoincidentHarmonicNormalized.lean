import BinomialPowerSums.CoincidentHarmonicDigits
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Prime residues of harmonic corrections divided by their seeds -/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open Finset PowerSeries Companions
open scoped PowerSeries
noncomputable section

private def seedZ (r : ℕ) : ℤ⟦X⟧ := mk fun n ↦ (ordinary r n : ℤ)
def seed (r : ℕ) : ℚ⟦X⟧ := map (Int.castRingHom ℚ) (seedZ r)
def inverse (r : ℕ) : ℚ⟦X⟧ := map (Int.castRingHom ℚ) (invOfUnit (seedZ r) 1)
def harmonic (r : ℕ) : ℚ⟦X⟧ := mk (harmonicCorrection r)
def normalized (r : ℕ) : ℚ⟦X⟧ := harmonic r * inverse r

@[simp] theorem coeff_seed (r n : ℕ) : coeff n (seed r) = (ordinary r n : ℚ) := by
  simp [seed,seedZ]

@[simp] theorem coeff_harmonic (r n : ℕ) : coeff n (harmonic r) = harmonicCorrection r n := by
  simp [harmonic]

theorem seed_inverse (r : ℕ) : seed r * inverse r = 1 := by
  rw [seed,inverse,← map_mul,mul_invOfUnit _ 1 (by simp [seedZ,ordinary]),map_one]

theorem inverse_seed (r : ℕ) : inverse r * seed r = 1 := by rw [mul_comm,seed_inverse]

theorem seed_normalized (r : ℕ) : seed r * normalized r = harmonic r := by
  rw [normalized,mul_left_comm,seed_inverse,mul_one]

theorem inverse_integral (r p n : ℕ) (hp : p.Prime) : padicNorm p (coeff n (inverse r)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [inverse,coeff_map,Int.coe_castRingHom]
  exact padicNorm.of_int _

theorem normalized_before (r p n : ℕ) (hp : p.Prime) (hn : n < p) :
    padicNorm p (coeff n (normalized r)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [normalized,coeff_mul]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨i,j⟩ hij
  have he := mem_antidiagonal.mp hij
  rw [padicNorm.mul,coeff_harmonic]
  exact mul_le_one₀ (harmonicCorrection_before_prime r p i hp (by omega))
    (padicNorm.nonneg _) (inverse_integral r p j hp)

theorem normalized_small (r p n : ℕ) (hp : p.Prime) (hn : n < p^2) :
    padicNorm p ((p:ℚ)*coeff n (normalized r)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [normalized,coeff_mul,Finset.mul_sum]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨i,j⟩ hij
  have he := mem_antidiagonal.mp hij
  rw [← mul_assoc,padicNorm.mul,coeff_harmonic]
  exact mul_le_one₀ (harmonicCorrection_small r p i hp (by omega))
    (padicNorm.nonneg _) (inverse_integral r p j hp)

theorem coeff_trunc_expand {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0)
    (f g : R⟦X⟧) (n : ℕ) :
    coeff n ((trunc p f : R⟦X⟧)*expand p hp g) = coeff (n%p) f*coeff (n/p) g := by
  have hp' : 0 < p := Nat.pos_of_ne_zero hp
  rw [coeff_mul]
  rw [Finset.sum_eq_single (n%p,p*(n/p))]
  · simp only [Polynomial.coeff_coe,coeff_trunc,if_pos (Nat.mod_lt n hp'),coeff_expand_mul]
  · rintro ⟨i,j⟩ hij hneq
    have he := mem_antidiagonal.mp hij
    by_cases hi : i < p
    · by_cases hj : p ∣ j
      · obtain ⟨q,rfl⟩ := hj
        have him : n%p=i := by rw [← he]; simp [Nat.add_mod,Nat.mod_eq_of_lt hi]
        have hq : n/p=q := by rw [← he,Nat.add_mul_div_left _ _ hp',Nat.div_eq_of_lt hi,zero_add]
        exact False.elim (hneq (by simp only [him,hq]))
      · rw [coeff_expand_of_not_dvd p hp g hj,mul_zero]
    · rw [Polynomial.coeff_coe,coeff_trunc,if_neg hi,zero_mul]
  · intro hn
    exact False.elim (hn (mem_antidiagonal.mpr (Nat.mod_add_div n p)))

private theorem small_product {p n : ℕ} (hp : p.Prime) (f g : ℚ⟦X⟧)
    (hf : ∀ i ≤ n, padicNorm p (coeff i f) < 1)
    (hg : ∀ i ≤ n, padicNorm p (coeff i g) ≤ 1) :
    padicNorm p (coeff n (f*g)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [coeff_mul]
  apply padicNorm.sum_lt' _ zero_lt_one
  rintro ⟨i,j⟩ hij
  have he := mem_antidiagonal.mp hij
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) (hg j (by omega))).trans_lt
    (hf i (by omega))

private def seedError (r p : ℕ) (hp : p ≠ 0) : ℚ⟦X⟧ :=
  seed r - (trunc p (seed r) : ℚ⟦X⟧)*expand p hp (seed r)

private def harmonicError (r p : ℕ) (hp : p ≠ 0) : ℚ⟦X⟧ :=
  C (p:ℚ)*harmonic r - (trunc p (seed r) : ℚ⟦X⟧)*expand p hp (harmonic r)

private theorem seedError_small (r p n : ℕ) (hp : p.Prime) (hr : 0 < r) :
    padicNorm p (coeff n (seedError r p hp.ne_zero)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [seedError,map_sub,coeff_seed,coeff_trunc_expand,coeff_seed,coeff_seed]
  have he : p*(n/p)+n%p=n := Nat.div_add_mod n p
  have hz : (ordinary r n : ZMod p) =
      (ordinary r (n%p) : ZMod p)*(ordinary r (n/p) : ZMod p) := by
    simpa only [he,mul_comm] using ordinary_lucas hp hr (n/p) (n%p) (Nat.mod_lt _ hp.pos)
  have hd : (p:ℤ) ∣ (ordinary r n : ℤ)-
      (ordinary r (n%p) : ℤ)*(ordinary r (n/p) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero] using hz
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
    (padicNorm.int_lt_one_iff _).mpr hd

private theorem harmonicError_small (r p n : ℕ) (hp : p.Prime) (hr : 0 < r)
    (hn : n < p^2) :
    padicNorm p (coeff n (harmonicError r p hp.ne_zero)) < 1 := by
  rw [harmonicError,map_sub,coeff_C_mul,coeff_harmonic,coeff_trunc_expand,
    coeff_seed,coeff_harmonic]
  exact harmonicCorrection_lucas r p n hp hr hn

private theorem expanded_integral (r p n : ℕ) (hp : p.Prime) (hn : n < p^2) :
    padicNorm p (coeff n (expand p hp.ne_zero (normalized r))) ≤ 1 := by
  rw [coeff_expand]
  split_ifs
  · apply normalized_before r p (n/p) hp
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_two] using hn)
  · simp

/-- After division by the integral unit seed, the harmonic correction has
only its own high-digit coefficients as scaled residues. -/
theorem normalized_lucas (r p n : ℕ) (hp : p.Prime) (hr : 0 < r) (hn : n < p^2) :
    padicNorm p ((p:ℚ)*coeff n (normalized r) -
      if p ∣ n then coeff (n/p) (normalized r) else 0) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have he : C (p:ℚ)*normalized r-expand p hp.ne_zero (normalized r) =
      inverse r * (harmonicError r p hp.ne_zero -
        seedError r p hp.ne_zero * expand p hp.ne_zero (normalized r)) := by
    symm
    unfold harmonicError seedError
    rw [← seed_normalized r,map_mul]
    calc
      _ = (inverse r*seed r)*
          (C (p:ℚ)*normalized r-expand p hp.ne_zero (normalized r)) := by ring
      _ = _ := by rw [inverse_seed,one_mul]
  rw [← coeff_expand p hp.ne_zero (normalized r),← coeff_C_mul,← map_sub,he,mul_comm]
  apply small_product hp _ (inverse r)
  · intro i hi
    rw [map_sub]
    apply lt_of_le_of_lt padicNorm.sub
    apply max_lt (harmonicError_small r p i hp hr (by omega))
    apply small_product hp
    · intro j _
      exact seedError_small r p j hp hr
    · intro j hj
      exact expanded_integral r p j hp (by omega)
  · intro i _
    exact inverse_integral r p i hp

end
end BinomialPowerSums.Coincident.HarmonicDigits
