module

public import BinomialPowerSums.FormalNilpotentSolutions
public import BinomialPowerSums.NilpotentExponentialBlocks

/-! # Exact formal local monodromy bounds on the complete solution space

Logarithm translation is an actual differential ring automorphism.  For
every nilpotent-residue system, its variation has vanishing `q`th power
on all solutions exactly when the residue has vanishing `q`th power.
This proves the formal local comparison, without making a geometric
cohomology or analytic continuation assumption.
-/

@[expose] public section

noncomputable section

namespace BinomialPowerSums.FormalNilpotentLogarithm

open Polynomial

variable {R : Type*} [Ring R]

/-- Inverse translation of the polynomial logarithm. -/
def inverseTranslation : R[X] →+* R[X] :=
  eval₂RingHom' C (X - 1)
    (fun a => (commute_X (C a)).symm.sub_right (Commute.one_right (C a)))

@[simp] theorem inverseTranslation_C (a : R) : inverseTranslation (C a) = C a := by
  simp [inverseTranslation]

@[simp] theorem inverseTranslation_X : inverseTranslation (X : R[X]) = X - 1 := by
  simp [inverseTranslation]

@[simp] theorem inverseTranslation_translation (p : R[X]) :
    inverseTranslation (translation p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp

@[simp] theorem translation_inverseTranslation (p : R[X]) :
    translation (inverseTranslation p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp

/-- Translation is invertible even when the coefficient ring is noncommutative. -/
def translationEquiv : R[X] ≃+* R[X] :=
  { translation with
    invFun := inverseTranslation
    left_inv := inverseTranslation_translation
    right_inv := translation_inverseTranslation }

/-- Translation of the formal logarithm commutes with its derivative. -/
theorem derivative_translation (p : R[X]) :
    derivative (translation p) = translation (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    rw [map_mul, derivative_mul, ih, translation_X]
    simp only [derivative_X, derivative_one, add_zero, mul_one,
      derivative_mul, map_add, map_mul, translation_X, mul_one]

end BinomialPowerSums.FormalNilpotentLogarithm

namespace BinomialPowerSums.FormalNilpotentFundamental

open PowerSeries

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- Formal logarithm translation as an automorphism of the entire series ring. -/
def translationEquiv : LogSeries R ≃+* LogSeries R :=
  { translation with
    invFun := PowerSeries.map FormalNilpotentLogarithm.inverseTranslation
    left_inv := by
      intro f
      apply PowerSeries.ext
      intro n
      simp [translation, coeff_map]
    right_inv := by
      intro f
      apply PowerSeries.ext
      intro n
      simp [translation, coeff_map] }

omit [Algebra ℚ R] in
@[simp] theorem translationEquiv_apply (f : LogSeries R) :
    translationEquiv f = translation f := rfl

/-- The automorphism preserves the total Euler derivative. -/
theorem translation_differential (f : LogSeries R) :
    derivative (translationEquiv f) = translationEquiv (derivative f) := by
  apply PowerSeries.ext
  intro n
  simp only [translationEquiv_apply, coeff_derivative, translation, coeff_map,
    map_add, Nat.cast_smul_eq_nsmul, map_nsmul,
    FormalNilpotentLogarithm.derivative_translation]

/-- The variation operator of this actual formal local automorphism. -/
def variation (f : LogSeries R) : LogSeries R := translation f - f

theorem variation_fundamental_constant (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) (c : R) :
    variation (fundamental A hA * constant c) = fundamental A hA *
      constant ((IsNilpotent.exp (coeff 0 A) - 1) * c) := by
  rw [variation, map_mul, translation_fundamental, translation_constant,
    map_mul, map_sub, map_one]
  change fundamental A hA * constant (IsNilpotent.exp (coeff 0 A)) * constant c -
      fundamental A hA * constant c = _
  noncomm_ring

/-- Every power of the variation is explicitly computed on every solution. -/
theorem iterate_variation_fundamental (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (c : R) (q : ℕ) :
    (variation^[q]) (fundamental A hA * constant c) = fundamental A hA *
      constant ((IsNilpotent.exp (coeff 0 A) - 1) ^ q * c) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih, variation_fundamental_constant, pow_succ', mul_assoc]

theorem iterate_variation_solution (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (Y : LogSeries R) (hY : derivative Y = lift A * Y) (q : ℕ) :
    (variation^[q]) Y = fundamental A hA *
      constant ((IsNilpotent.exp (coeff 0 A) - 1) ^ q * initial Y) := by
  conv_lhs => rw [solution_eq_fundamental A hA Y hY]
  exact iterate_variation_fundamental A hA (initial Y) q

/-- The entire filtration by kernels of powers of variation is computed
by the corresponding residue kernels on initial values. -/
theorem iterate_variation_eq_zero_iff (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (Y : LogSeries R) (hY : derivative Y = lift A * Y) (q : ℕ) :
    (variation^[q]) Y = 0 ↔ (coeff 0 A) ^ q * initial Y = 0 := by
  rw [iterate_variation_solution A hA Y hY,
    (fundamental_isUnit A hA).mul_right_eq_zero]
  have hc (c : R) : constant c = 0 ↔ c = 0 := by
    constructor
    · intro h
      simpa only [initial_constant, map_zero] using congrArg initial h
    · intro h
      rw [h, map_zero]
  rw [hc, NilpotentExponentialBlocks.exp_sub_one_pow_mul_eq_zero_iff hA q]

/-- A solution is fixed by formal monodromy precisely when its initial
value is in the residue kernel. -/
theorem translation_fixed_iff (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (Y : LogSeries R) (hY : derivative Y = lift A * Y) :
    translation Y = Y ↔ coeff 0 A * initial Y = 0 := by
  simpa only [Function.iterate_one, variation, sub_eq_zero, pow_one] using
    iterate_variation_eq_zero_iff A hA Y hY 1

/-- The formal monodromy bound on the whole solution space is exactly the residue bound. -/
theorem monodromy_bound_iff (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) (q : ℕ) :
    (∀ Y : LogSeries R, derivative Y = lift A * Y → (variation^[q]) Y = 0) ↔
      (coeff 0 A) ^ q = 0 := by
  constructor
  · intro h
    have hz := h (fundamental A hA) (fundamental_equation A hA)
    rw [iterate_variation_solution A hA _ (fundamental_equation A hA),
      initial_fundamental, mul_one] at hz
    have hi := congrArg initial hz
    rw [map_mul, initial_fundamental, initial_constant, one_mul, map_zero] at hi
    exact (NilpotentExponentialBlocks.exp_sub_one_pow_eq_zero_iff hA q).mp hi
  · intro hq Y hY
    rw [iterate_variation_solution A hA Y hY,
      (NilpotentExponentialBlocks.exp_sub_one_pow_eq_zero_iff hA q).mpr hq,
      zero_mul, map_zero, mul_zero]

/-- Every strict failure of the residue bound is witnessed by an actual solution. -/
theorem exists_long_solution (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    {q : ℕ} (hq : (coeff 0 A) ^ q ≠ 0) :
    ∃ Y : LogSeries R, derivative Y = lift A * Y ∧ (variation^[q]) Y ≠ 0 := by
  by_contra h
  push Not at h
  exact hq ((monodromy_bound_iff A hA q).mp h)

end BinomialPowerSums.FormalNilpotentFundamental
