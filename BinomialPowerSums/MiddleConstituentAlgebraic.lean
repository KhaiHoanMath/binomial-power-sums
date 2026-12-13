import BinomialPowerSums.MiddleConstituentFinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Constants in algebraic extensions of differential fields

Over a differential field with no new constants, a constant algebraic
over that field is already algebraic over the base. Differentiating
the relation expressing the first dependent power gives the assertion
coefficient by coefficient.
-/

namespace BinomialPowerSums.PeriodSubquotient

open Polynomial
open scoped Differential

noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2500] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

section Constants

variable (U : Type*) [Field U] [Algebra K U] [Differential U] [Differential.ContainConstants K U]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra U Ω] [IsScalarTower K U Ω]
  [Differential Ω] [DifferentialAlgebra U Ω]

/-- Differentiate the minimal relation of a differential constant.
Independence of the lower powers forces every coefficient to be constant. -/
theorem constant_algebraic_of_integral {x : Ω} (hx : IsIntegral U x) (hd : x′ = 0) :
    IsAlgebraic K x := by
  let n := (minpoly U x).natDegree
  have hs : x ^ n ∈ Submodule.span U (Set.range fun i : Fin n => x ^ i.val) :=
    hx.mem_span_pow ⟨X ^ n, by simp⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun U).mp hs
  have hc : ∀ i, (a i)′ = 0 := by
    apply Fintype.linearIndependent_iff.mp (linearIndependent_pow x)
    simp only [Algebra.smul_def] at ha
    have h := congrArg (Differential.deriv : Derivation ℤ Ω Ω) ha
    simp only [map_sum, Derivation.leibniz, deriv_algebraMap,
      Derivation.leibniz_pow, hd, smul_zero, zero_add, smul_eq_mul, mul_zero] at h
    simpa only [Algebra.smul_def, mul_comm] using h
  choose b hb using fun i => mem_range_of_deriv_eq_zero K (hc i)
  refine ⟨X ^ n - ∑ i, C (b i) * X ^ i.val, ?_, ?_⟩
  · apply sub_ne_zero.mpr
    intro he
    have h := degree_sum_fin_lt b
    rw [← he, degree_X_pow] at h
    exact lt_irrefl _ h
  · rw [map_sub, map_sum, map_pow, aeval_X, sub_eq_zero, ← ha]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow, aeval_X, aeval_C, IsScalarTower.algebraMap_apply K U Ω,
      hb, Algebra.smul_def]

end Constants

end
end BinomialPowerSums.PeriodSubquotient
