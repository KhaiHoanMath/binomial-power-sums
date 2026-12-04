import BinomialPowerSums.BoundedDenominators
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! # Rational diagonals and global boundedness

Normalize the denominator to have constant term one and clear rational
coefficients in both numerator and denominator.
Rescaling every variable by that constant term gives a denominator polynomial
with constant term one after division by the same integer.
-/

namespace BinomialPowerSums

open MvPowerSeries

noncomputable section

/-- The diagonal multi-index in finitely many variables. -/
def diagonalIndex (k n : ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

private theorem diagonalIndex_degree (k n : ℕ) : (diagonalIndex k n).degree = k*n := by
  simp [Finsupp.degree_eq_sum, diagonalIndex]

private theorem coeff_rescale_const {σ R : Type*} [CommRing R]
    (a : R) (F : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => a) F) = a^d.degree * coeff d F := by
  simp [coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

private theorem map_rescale_int {σ : Type*} (A : ℕ) (F : MvPowerSeries σ ℤ) :
    map (Int.castRingHom ℚ) (rescale (fun _ => (A:ℤ)) F) =
      rescale (fun _ => (A:ℚ)) (map (Int.castRingHom ℚ) F) := by
  ext d
  simp only [coeff_rescale_const, coeff_map, Int.coe_castRingHom]
  push_cast
  rfl

/-- Clearing the constant term makes a regular multivariate quotient integral
coefficient by coefficient after a simultaneous dilation of all variables. -/
theorem integral_rescale_of_regular_quotient {σ : Type*}
    (P Q : MvPowerSeries σ ℤ) (A : ℕ) (hQ : constantCoeff Q = (A:ℤ))
    (F : MvPowerSeries σ ℚ) (hF : map (Int.castRingHom ℚ) Q * F = map (Int.castRingHom ℚ) P) :
    ∃ I : MvPowerSeries σ ℤ, map (Int.castRingHom ℚ) I =
      C (A:ℚ) * rescale (fun _ => (A:ℚ)) F := by
  classical
  let Q' : MvPowerSeries σ ℤ := fun d => if d = 0 then 1 else (A:ℤ)^(d.degree-1)*coeff d Q
  have h₀ : constantCoeff Q' = (1:ℤˣ) := by
    change Q' 0 = (1:ℤ)
    simp [Q']
  have hnorm : C (A:ℤ)*Q' = rescale (fun _ => (A:ℤ)) Q := by
    ext d
    rw [coeff_C_mul, coeff_rescale_const]
    by_cases h : d = 0
    · subst d
      rw [coeff_zero_eq_constantCoeff_apply, h₀, coeff_zero_eq_constantCoeff_apply, hQ]
      simp
    · have hd : d.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff d).mp h
      change (A:ℤ) * Q' d = _
      dsimp only [Q']
      rw [if_neg h, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  let f := map (σ := σ) (Int.castRingHom ℚ)
  let G := rescale (fun _ : σ => (A:ℚ)) F
  have heq : f Q' * (C (A:ℚ) * G) = f (rescale (fun _ => (A:ℤ)) P) := by
    calc
      _ = f (C (A:ℤ)*Q') * G := by simp [f, mul_assoc, mul_left_comm]
      _ = _ := by rw [hnorm, map_rescale_int, map_rescale_int, ← map_mul, hF]
  refine ⟨Q'.invOfUnit 1 * rescale (fun _ => (A:ℤ)) P, ?_⟩
  change f (_*_) = _
  rw [map_mul, ← heq, ← mul_assoc, ← map_mul, invOfUnit_mul Q' 1 h₀, map_one, one_mul]

private def coefficientDenominator {σ : Type*} (P : MvPolynomial σ ℚ) : ℕ :=
  P.support.prod (fun d => (P.coeff d).den)

private theorem coefficientDenominator_pos {σ : Type*} (P : MvPolynomial σ ℚ) :
    0 < coefficientDenominator P := Finset.prod_pos fun _ _ => Rat.den_pos _

private theorem integral_polynomial_rescaling {σ : Type*} (P : MvPolynomial σ ℚ) (A : ℕ)
    (hA : coefficientDenominator P ∣ A) :
    ∃ I : MvPowerSeries σ ℤ, map (Int.castRingHom ℚ) I = C (A:ℚ) * (P : MvPowerSeries σ ℚ) := by
  classical
  have hden (d : σ →₀ ℕ) : (P.coeff d).den ∣ A := by
    by_cases h : d ∈ P.support
    · exact (Finset.dvd_prod_of_mem _ h).trans hA
    · simp [MvPolynomial.notMem_support_iff.mp h]
  have h (d : σ →₀ ℕ) : ∃ z : ℤ, P.coeff d * ((A:ℤ):ℚ) = z :=
    (integral_mul_iff_den_dvd _ _).mpr (Int.natCast_dvd_natCast.mpr (hden d))
  choose I hI using h
  refine ⟨I, ?_⟩
  ext d
  change ((I d : ℤ) : ℚ) = coeff d (C (A:ℚ) * (P : MvPowerSeries σ ℚ))
  rw [coeff_C_mul, MvPolynomial.coeff_coe]
  simpa [mul_comm] using (hI d).symm

/-- A rational germ equal on a tail to the diagonal of a rational function
regular at the origin, with numerator and denominator over the rationals. -/
def IsRationalDiagonalGerm (u : ℕ → ℚ) : Prop :=
  ∃ k N : ℕ, ∃ P Q : MvPolynomial (Fin k) ℚ, ∃ F : MvPowerSeries (Fin k) ℚ,
    constantCoeff (Q : MvPowerSeries (Fin k) ℚ) ≠ 0 ∧
      (Q : MvPowerSeries (Fin k) ℚ) * F = (P : MvPowerSeries (Fin k) ℚ) ∧
      ∀ n ≥ N, u n = coeff (diagonalIndex k n) F

/-- The diagonal of a rational function regular at the origin is globally
bounded, including after an arbitrary finite change of coefficients. -/
theorem IsRationalDiagonalGerm.globallyBounded {u : ℕ → ℚ} (h : IsRationalDiagonalGerm u) :
    GloballyBounded u := by
  obtain ⟨k, N, P, Q, F, hQ, hF, h⟩ := h
  let c := constantCoeff (Q : MvPowerSeries (Fin k) ℚ)
  let P' := MvPolynomial.C c⁻¹ * P
  let Q' := MvPolynomial.C c⁻¹ * Q
  have hQ' : constantCoeff (Q' : MvPowerSeries (Fin k) ℚ) = 1 := by
    simp [Q', c, MvPolynomial.coe_mul, MvPolynomial.coe_C, hQ]
  have hF' : (Q' : MvPowerSeries (Fin k) ℚ) * F = (P' : MvPowerSeries (Fin k) ℚ) := by
    simp only [P', Q', MvPolynomial.coe_mul, mul_assoc, hF]
  let A := coefficientDenominator P' * coefficientDenominator Q'
  have hA : 0 < A := Nat.mul_pos (coefficientDenominator_pos _) (coefficientDenominator_pos _)
  obtain ⟨PI, hPI⟩ := integral_polynomial_rescaling P' A (dvd_mul_right _ _)
  obtain ⟨QI, hQI⟩ := integral_polynomial_rescaling Q' A (dvd_mul_left _ _)
  have hQ₀ := congrArg constantCoeff hQI
  rw [constantCoeff_map, map_mul, constantCoeff_C, hQ', mul_one] at hQ₀
  change ((constantCoeff QI : ℤ):ℚ) = (A:ℚ) at hQ₀
  have hQI₀ : constantCoeff QI = (A:ℤ) := by exact_mod_cast hQ₀
  have hFI : map (Int.castRingHom ℚ) QI * F = map (Int.castRingHom ℚ) PI := by
    rw [hPI, hQI, mul_assoc, hF']
  obtain ⟨I, hI⟩ := integral_rescale_of_regular_quotient PI QI A hQI₀ F hFI
  refine ⟨A, A^k, N, hA, pow_pos hA _, fun n hn => ⟨coeff (diagonalIndex k n) I, ?_⟩⟩
  have h' := congrArg (coeff (diagonalIndex k n)) hI
  rw [coeff_map, coeff_C_mul, coeff_rescale_const, diagonalIndex_degree, pow_mul] at h'
  simpa [h n hn, mul_assoc] using h'.symm

/-- Multiplication by a rational scalar and a finite change of coefficients
preserve a rational diagonal presentation. -/
theorem IsRationalDiagonalGerm.smul_of_tail {u v : ℕ → ℚ} (h : IsRationalDiagonalGerm u)
    (c : ℚ) {N : ℕ} (hv : ∀ n ≥ N, v n = c * u n) : IsRationalDiagonalGerm v := by
  obtain ⟨k, A, P, Q, F, hQ, hF, hu⟩ := h
  refine ⟨k, max A N, MvPolynomial.C c * P, Q, C c * F, hQ, ?_, ?_⟩
  · rw [mul_left_comm, hF, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  · intro n hn
    rw [hv n (by omega), hu n (by omega), coeff_C_mul]


end

end BinomialPowerSums
