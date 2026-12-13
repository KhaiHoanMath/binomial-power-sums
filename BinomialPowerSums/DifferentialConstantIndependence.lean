import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Independence of constants after extending a differential field

If all constants of a differential field belong to a subfield `C`, then
constants in any larger differential field that are linearly independent
over `C` remain linearly independent over the original field. This is the
linear-disjointness step used in comparing Picard–Vessiot extensions.
No closure or existence theorem for a common differential extension is
assumed or asserted.
-/

namespace BinomialPowerSums.DifferentialConstants

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {C K E : Type*} [Field C] [Field K] [Field E]
  [Differential K] [Differential E]
  [Algebra C K] [Algebra K E] [Algebra C E] [IsScalarTower C K E]
  [DifferentialAlgebra K E]

/-- Enlarging a differential field does not introduce a linear relation
among constants that were independent over its original constant field. -/
theorem independent_over_differential_field
    (hc : ∀ a : K, a′ = 0 → ∃ c : C, a = algebraMap C K c)
    {n : ℕ} (u : Fin n → E) (hu : ∀ i, (u i)′ = 0)
    (hi : LinearIndependent C u) : LinearIndependent K u := by
  classical
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    have htail : LinearIndependent K (fun i : Fin n => u i.succ) :=
      ih (fun i => u i.succ) (fun i => hu i.succ) (linearIndependent_finSucc.mp hi).1
    apply linearIndependent_finSucc.mpr
    refine ⟨htail,?_⟩
    intro hm
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    have ha' : (∑ i, algebraMap K E (a i)*u i.succ) = u 0 := by
      simpa only [Algebra.smul_def,Fin.tail] using ha
    have hd := congrArg Differential.deriv ha'
    simp only [map_sum,Derivation.leibniz,deriv_algebraMap,hu,
      smul_eq_mul,mul_zero,zero_add] at hd
    have hz : ∑ i, (a i)′ • u i.succ = 0 := by
      simpa only [Algebra.smul_def,mul_comm] using hd
    have hconst (i : Fin n) : (a i)′ = 0 :=
      Fintype.linearIndependent_iff.mp htail _ hz i
    choose b hb using fun i => hc (a i) (hconst i)
    apply (linearIndependent_finSucc.mp hi).2
    apply (Submodule.mem_span_range_iff_exists_fun C).mpr
    refine ⟨b,?_⟩
    have he (i : Fin n) : algebraMap K E (a i) = algebraMap C E (b i) := by
      rw [hb,← IsScalarTower.algebraMap_apply C K E]
    simpa only [Algebra.smul_def,Fin.tail,he] using ha'

end
end BinomialPowerSums.DifferentialConstants
