module

public import BinomialPowerSums.FormalNilpotentFundamental

/-! # Complete formal solution spaces for nilpotent-residue systems

Every logarithmic solution is the constructed fundamental matrix times
a unique constant.  Consequently initial data at `(x,L)=(0,0)` classify
all solutions, and the logarithmic translation action is exactly the
finite exponential of the residue on these initial data.
-/

@[expose] public section

noncomputable section

namespace BinomialPowerSums.FormalNilpotentFundamental

open PowerSeries

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The constant inclusion into the formal logarithmic ring. -/
def constant : R →+* LogSeries R := PowerSeries.C.comp Polynomial.C

/-- Evaluation of both formal variables at zero. -/
def initial : LogSeries R →+* R := Polynomial.constantCoeff.comp PowerSeries.constantCoeff

omit [Algebra ℚ R] in
@[simp] theorem constant_apply (r : R) : constant r = C (Polynomial.C r) := rfl

omit [Algebra ℚ R] in
theorem initial_apply (f : LogSeries R) : initial f = (coeff 0 f).coeff 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  rfl

omit [Algebra ℚ R] in
@[simp] theorem initial_constant (r : R) : initial (constant r) = r := by
  simp [initial, constant]

@[simp] theorem derivative_constant (r : R) : derivative (constant r) = 0 := by
  simp [constant]

/-- There are no nonconstant horizontal elements in the formal logarithmic ring. -/
theorem derivative_eq_zero_iff (f : LogSeries R) :
    derivative f = 0 ↔ f = constant (initial f) := by
  let : IsAddTorsionFree R := IsAddTorsionFree.of_module_rat R
  constructor
  · intro hf
    apply PowerSeries.ext
    intro n
    have hn := congrArg (coeff n) hf
    rw [coeff_derivative, map_zero] at hn
    by_cases hzero : n = 0
    · subst n
      simp only [Nat.cast_zero, zero_smul, zero_add] at hn
      rw [constant_apply, coeff_zero_C, initial_apply]
      exact Polynomial.eq_C_of_derivative_eq_zero hn
    · rw [constant_apply, coeff_C, if_neg hzero]
      let p := coeff n f
      have hp : (n : ℚ) • p + Polynomial.derivative p = 0 := hn
      have htop := congrArg (fun t : Polynomial R => t.coeff p.natDegree) hp
      rw [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_derivative,
        Polynomial.coeff_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree),
        zero_mul, add_zero] at htop
      have hlead : p.leadingCoeff = 0 :=
        (smul_eq_zero.mp htop).resolve_left (Nat.cast_ne_zero.mpr hzero)
      exact Polynomial.leadingCoeff_eq_zero.mp hlead
  · intro hf
    rw [hf, derivative_constant]

@[simp] theorem initial_fundamental (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) :
    initial (fundamental A hA) = 1 := by
  rw [initial_apply, fundamental, FormalNilpotentGauge.coeff_mul_split]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    lift, coeff_map, coeff_zero_eq_constantCoeff_apply,
    FormalNilpotentGauge.constantCoeff_gauge, map_one, one_mul]
  exact FormalNilpotentLogarithm.coeff_zero_exponential
    (by simpa only [coeff_zero_eq_constantCoeff_apply] using hA)

/-- A solution of the original formal system is uniquely determined by its initial matrix. -/
theorem solution_eq_fundamental (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (Y : LogSeries R) (hY : derivative Y = lift A * Y) :
    Y = fundamental A hA * constant (initial Y) := by
  let u := (fundamental_isUnit A hA).unit
  have hu : (u : LogSeries R) = fundamental A hA := (fundamental_isUnit A hA).unit_spec
  let Z : LogSeries R := (↑u⁻¹ : LogSeries R) * Y
  have he : Y = fundamental A hA * Z := by
    rw [← hu]
    dsimp [Z]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hd := congrArg derivative he
  rw [derivative_mul, fundamental_equation, hY, mul_assoc, ← he] at hd
  have hz : fundamental A hA * derivative Z = 0 := by
    apply add_left_cancel (a := lift A * Y)
    simpa only [add_zero] using hd.symm
  have hz' : derivative Z = 0 := by
    rw [← hu] at hz
    exact (Units.isUnit u).mul_left_cancel (hz.trans (mul_zero _).symm)
  have hc : Z = constant (initial Z) := (derivative_eq_zero_iff Z).mp hz'
  have hi : initial Y = initial Z := by
    rw [he, map_mul, initial_fundamental, one_mul]
  calc
    Y = fundamental A hA * Z := he
    _ = fundamental A hA * constant (initial Y) := by rw [hc, ← hi]

/-- Every constant initial matrix gives a genuine logarithmic solution. -/
theorem fundamental_mul_constant_solution (A : R⟦X⟧)
    (hA : IsNilpotent (coeff 0 A)) (c : R) :
    derivative (fundamental A hA * constant c) =
      lift A * (fundamental A hA * constant c) := by
  rw [derivative_mul, fundamental_equation, derivative_constant, mul_zero,
    add_zero, mul_assoc]

/-- Existence and uniqueness for every initial matrix, in the complete logarithmic space. -/
theorem existsUnique_solution (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) (c : R) :
    ∃! Y : LogSeries R, derivative Y = lift A * Y ∧ initial Y = c := by
  refine ⟨fundamental A hA * constant c, ?_, ?_⟩
  · exact ⟨fundamental_mul_constant_solution A hA c,
      by rw [map_mul, initial_fundamental, initial_constant, one_mul]⟩
  · intro Y hY
    rw [solution_eq_fundamental A hA Y hY.1, hY.2]

omit [Algebra ℚ R] in
@[simp] theorem translation_constant (c : R) : translation (constant c) = constant c := by
  simp [translation, constant]

/-- The complete solution-space action is multiplication by `exp(A(0))` on initial data. -/
theorem translation_solution (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (Y : LogSeries R) (hY : derivative Y = lift A * Y) :
    translation Y = fundamental A hA * constant (IsNilpotent.exp (coeff 0 A) * initial Y) := by
  conv_lhs => rw [solution_eq_fundamental A hA Y hY]
  rw [map_mul, translation_fundamental, translation_constant, map_mul, ← mul_assoc]
  rfl

end BinomialPowerSums.FormalNilpotentFundamental
