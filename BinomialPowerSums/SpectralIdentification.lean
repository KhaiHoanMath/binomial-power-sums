import BinomialPowerSums.ComplexSpectrum
import BinomialPowerSums.Spectra
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Identification of the real and cyclotomic spectra -/

namespace BinomialPowerSums.Characteristic

open Complex Polynomial
open BinomialPowerSums.Spectra
open scoped BigOperators

noncomputable section

/-- The primitive complex root of order `2r` used for the spectral parametrization. -/
def phase (r : ℕ) : ℂ := exp (2 * Real.pi * I / (2 * r : ℕ))

private def halfPhase (r j : ℕ) : ℂ := exp ((angle r j : ℂ) * I)

private theorem phase_pow_r {r : ℕ} (hr : 0 < r) : phase r ^ r = -1 := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [phase, ← exp_nat_mul, ← exp_pi_mul_I]
  congr 1
  push_cast
  field_simp

private theorem phase_pow_pow {r : ℕ} (hr : 0 < r) (j : ℕ) :
    (phase r ^ j) ^ r = (-1 : ℂ) ^ j := by
  rw [← pow_mul, Nat.mul_comm j r, pow_mul, phase_pow_r hr]

private theorem phase_eq_halfPhase_sq {r : ℕ} (hr : 0 < r) (j : ℕ) :
    phase r ^ j = halfPhase r j ^ 2 := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [phase, halfPhase, ← exp_nat_mul, ← exp_nat_mul]
  congr 1
  simp only [angle, ofReal_mul, ofReal_div, ofReal_natCast, ofReal_ofNat,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem halfPhase_pow_ordinary {r : ℕ} (hr : 0 < r) (k : ℕ) :
    halfPhase r (2*k) ^ r = (-1 : ℂ) ^ k := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [halfPhase, ← exp_nat_mul, ← exp_pi_mul_I, ← exp_nat_mul]
  congr 1
  simp only [angle, ofReal_mul, ofReal_div, ofReal_natCast, ofReal_ofNat,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem halfPhase_pow_twice {r : ℕ} (hr : 0 < r) (j : ℕ) :
    halfPhase r j ^ (2*r) = (-1 : ℂ) ^ j := by
  rw [pow_mul, ← phase_eq_halfPhase_sq hr, phase_pow_pow hr]

private theorem halfAngle_sum {r : ℕ} (hr : 0 < r) (j : ℕ) :
    1 + phase r ^ j = (2 * (Real.cos (angle r j) : ℂ)) * halfPhase r j := by
  rw [phase_eq_halfPhase_sq hr, halfPhase, ofReal_cos, Complex.cos, neg_mul, exp_neg]
  have hn := exp_ne_zero ((angle r j : ℂ) * I)
  field_simp
  ring

private theorem ordinary_eval {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (1 + phase r ^ (2*k)) ^ r = (ordinaryValue r k : ℂ) := by
  rw [halfAngle_sum hr, mul_pow, halfPhase_pow_ordinary hr, ordinaryValue]
  push_cast
  ring

theorem alternating_eval {r : ℕ} (hr : 0 < r) (k : ℕ) :
    -((1 + phase r ^ (2*k+1)) ^ (2*r)) = (alternatingValue r k : ℂ) := by
  rw [halfAngle_sum hr, mul_pow, halfPhase_pow_twice hr, alternatingValue]
  push_cast
  rw [pow_succ, pow_mul]
  norm_num

/-- The two trigonometric families occur among the complex spectral values. -/
theorem ordinary_mem_spectrum {r : ℕ} (hr : 0 < r) (k : Fin ((r+1)/2)) :
    (ordinaryValue r k : ℂ) ∈ spectrum ℂ r r 1 1 := by
  refine (mem_spectrum hr).mpr ⟨by exact_mod_cast ordinaryValue_ne_zero r k,
    phase r ^ (2*k.val), ?_, ?_⟩
  · rw [phase_pow_pow hr, pow_mul]
    norm_num
  · simpa using ordinary_eval hr k

theorem alternating_mem_spectrum {r : ℕ} (hr : 0 < r) (k : Fin (r/2)) :
    (alternatingValue r k : ℂ) ∈ spectrum ℂ r (2*r) (-1) (-1) := by
  refine (mem_spectrum hr).mpr ⟨by exact_mod_cast (alternatingValue_pos r k).ne',
    phase r ^ (2*k.val+1), ?_, ?_⟩
  · rw [phase_pow_pow hr, pow_succ, pow_mul]
    norm_num
  · simpa using alternating_eval hr k

/-- From each inverse pair of nonzero spectral parameters, choose an index in
the upper open semicircle, allowing its endpoint `1`. -/
private theorem half_representative {r e : ℕ} (hr : 0 < r) {s z : ℂ}
    (hs : s ^ 2 = 1) (hzr : z ^ r = s) (hze : z ^ e = 1) (hz : z ≠ -1) :
    ∃ j < r, (-1 : ℂ) ^ j = s ∧ (1 + phase r ^ j) ^ e = (1 + z) ^ e := by
  have h2 : 2*r ≠ 0 := by omega
  let : NeZero (2*r) := ⟨h2⟩
  have hprim : IsPrimitiveRoot (phase r) (2*r) := isPrimitiveRoot_exp _ h2
  have hz2 : z ^ (2*r) = 1 := by rw [Nat.mul_comm 2 r, pow_mul, hzr, hs]
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one hz2
  by_cases hir : i < r
  · exact ⟨i, hir, (phase_pow_pow hr i).symm.trans (by rw [hi', hzr]), by rw [hi']⟩
  have hne : i ≠ r := by
    rintro rfl
    exact hz (hi'.symm.trans (phase_pow_r hr))
  let j := 2*r-i
  have hj : j < r := by dsimp [j]; omega
  have hinv : phase r ^ j * z = 1 := by
    rw [← hi', ← pow_add, show j+i = 2*r by dsimp [j]; omega]
    exact hprim.pow_eq_one
  have hmul : (phase r ^ j) ^ r * s = 1 := by
    rw [← hzr, ← mul_pow, hinv, one_pow]
  have hsign : (phase r ^ j) ^ r = s := by
    calc
      _ = (phase r ^ j) ^ r * s^2 := by rw [hs, mul_one]
      _ = ((phase r ^ j) ^ r * s) * s := by ring
      _ = s := by rw [hmul, one_mul]
  refine ⟨j, hj, (phase_pow_pow hr j).symm.trans hsign, ?_⟩
  have hbase : (1 + phase r ^ j) * z = 1 + z := by rw [add_mul, hinv, one_mul, add_comm]
  calc
    _ = (1 + phase r ^ j) ^ e * z^e := by rw [hze, mul_one]
    _ = (1 + z) ^ e := by rw [← mul_pow, hbase]

theorem mem_ordinary_spectrum_iff {r : ℕ} (hr : 0 < r) (x : ℂ) :
    x ∈ spectrum ℂ r r 1 1 ↔ ∃ k : Fin ((r+1)/2), (ordinaryValue r k : ℂ) = x := by
  constructor
  · intro hx
    obtain ⟨hx0,z,hz,hx⟩ := (mem_spectrum hr).mp hx
    norm_num at hz hx
    have hn : z ≠ -1 := by
      rintro rfl
      exact hx0 (hx.symm.trans (by simp [hr.ne']))
    obtain ⟨j,hj,hs,hy⟩ := half_representative hr (by norm_num : (1 : ℂ)^2=1) hz hz hn
    obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hs
    have hj' : j = 2*k := by omega
    rw [hj'] at hj hy
    exact ⟨⟨k, by omega⟩, (ordinary_eval hr k).symm.trans (hy.trans hx)⟩
  · rintro ⟨k,rfl⟩
    exact ordinary_mem_spectrum hr k

theorem mem_alternating_spectrum_iff {r : ℕ} (hr : 0 < r) (x : ℂ) :
    x ∈ spectrum ℂ r (2*r) (-1) (-1) ↔ ∃ k : Fin (r/2), (alternatingValue r k : ℂ) = x := by
  constructor
  · intro hx
    obtain ⟨hx0,z,hz,hx⟩ := (mem_spectrum hr).mp hx
    norm_num at hz hx
    have he : z ^ (2*r) = 1 := by rw [Nat.mul_comm 2 r, pow_mul, hz]; norm_num
    have hn : z ≠ -1 := by
      rintro rfl
      exact hx0 (hx.symm.trans (by simp [Nat.ne_of_gt (show 0 < 2*r by omega)]))
    obtain ⟨j,hj,hs,hy⟩ := half_representative hr (by norm_num : (-1 : ℂ)^2=1) hz he hn
    obtain ⟨k, hk⟩ := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mp hs
    have hj' : j = 2*k+1 := by omega
    rw [hj'] at hj hy
    exact ⟨⟨k, by omega⟩, (alternating_eval hr k).symm.trans ((congrArg Neg.neg hy).trans hx)⟩
  · rintro ⟨k,rfl⟩
    exact alternating_mem_spectrum hr k

/-- The cyclotomic construction recovers each factor of the trigonometric products,
with exactly the multiplicity specified in the manuscript. -/
theorem ordinary_product {r : ℕ} (hr : 0 < r) :
    spectrumPolynomial ℂ r r 1 1 =
    ∏ k : Fin ((r+1)/2), (X - C (ordinaryValue r k : ℂ)) := by
  classical
  let f : Fin ((r+1)/2) ↪ ℂ :=
    ⟨_, Complex.ofReal_injective.comp (ordinary_injective r)⟩
  have hset : Finset.univ.map f = spectrum ℂ r r 1 1 := by
    ext x
    simp [mem_ordinary_spectrum_iff hr, f]
  rw [spectrumPolynomial, ← hset, Finset.prod_map]
  rfl

theorem alternating_product {r : ℕ} (hr : 0 < r) :
    spectrumPolynomial ℂ r (2*r) (-1) (-1) =
    ∏ k : Fin (r/2), (X - C (alternatingValue r k : ℂ)) := by
  classical
  let f : Fin (r/2) ↪ ℂ :=
    ⟨_, Complex.ofReal_injective.comp (alternating_strictAnti r).injective⟩
  have hset : Finset.univ.map f = spectrum ℂ r (2*r) (-1) (-1) := by
    ext x
    simp [mem_alternating_spectrum_iff hr, f]
  rw [spectrumPolynomial, ← hset, Finset.prod_map]
  rfl

/-- Both products in equations (1.5) and (1.6) have monic integral lifts. -/
theorem integral_trigonometric_characteristics {r : ℕ} (hr : 0 < r) :
    (∃ H : ℤ[X], H.Monic ∧ H.map (Int.castRingHom ℂ) =
      ∏ k : Fin ((r+1)/2), (X - C (ordinaryValue r k : ℂ))) ∧
    (∃ H : ℤ[X], H.Monic ∧ H.map (Int.castRingHom ℂ) =
      ∏ k : Fin (r/2), (X - C (alternatingValue r k : ℂ))) := by
  simpa only [ordinary_product hr, alternating_product hr] using integral_characteristics hr

end
end BinomialPowerSums.Characteristic
