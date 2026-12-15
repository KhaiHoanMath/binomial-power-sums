import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Wronskian criterion over a differential field

Normalize a column relation at its first nonzero coefficient.
Differentiation gives a relation on a strictly smaller family, so
the normalized coefficients are constants.
-/

namespace BinomialPowerSums.SeedDual

open scoped Differential
open Finset
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {E : Type} [Field E] [Differential E] [Algebra ℂ E]
    (hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ E c) {n : ℕ}

include hc

private theorem column_aux (f : Fin n → E) (hi : LinearIndependent ℂ f)
    (a : Fin n → E)
    (ha : ∀ i : Fin n, (∑ j, a j * Differential.deriv^[i.val] (f j)) = 0) :
    ∀ j, a j = 0 := by
  induction n with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    have ht := hi.comp (fun j : Fin n => j.succ) (Fin.succ_injective n)
    have htail (b : Fin (n+1) → E) (hb : b 0 = 0)
        (he : ∀ i : Fin n, (∑ j, b j * Differential.deriv^[i.val] (f j)) = 0) :
        ∀ j, b j = 0 := by
      have hz := ih _ ht (fun j => b j.succ) (fun i => by
        simpa only [Fin.sum_univ_succ,hb,zero_mul,zero_add,Function.comp_apply] using he i)
      exact Fin.cases hb hz
    by_cases h : a 0 = 0
    · exact htail _ h fun i => ha i.castSucc
    let b := fun j => (a 0)⁻¹ * a j
    have hb : b 0 = 1 := inv_mul_cancel₀ h
    have he (i : Fin (n+1)) : (∑ j, b j * Differential.deriv^[i.val] (f j)) = 0 := by
      simp only [b,mul_assoc,← mul_sum,ha,mul_zero]
    have hd : ∀ j, (b j)′ = 0 := by
      apply htail _ (by rw [hb,Derivation.map_one_eq_zero])
      intro i
      have e := congrArg Differential.deriv (he i.castSucc)
      simp only [map_sum,Derivation.leibniz,smul_eq_mul,sum_add_distrib,map_zero,
        Fin.val_castSucc] at e
      have e' := he i.succ
      simp only [Fin.val_succ,Function.iterate_succ_apply'] at e'
      rw [e',zero_add] at e
      simpa only [mul_comm] using e
    choose c hc' using fun j => (hc (b j)).mp (hd j)
    have hz : (∑ j, c j • f j) = 0 := by
      simpa only [Algebra.smul_def,← hc',Fin.val_zero,Function.iterate_zero_apply] using he 0
    have hc0 := Fintype.linearIndependent_iff.mp hi c hz 0
    have hx := hc' 0
    rw [hb,hc0,map_zero] at hx
    exact (one_ne_zero hx).elim

/-- A differential operator of order smaller than n killing n independent
solutions is identically zero. -/
theorem wronskian (f : Fin n → E) (hi : LinearIndependent ℂ f)
    (a : Fin n → E)
    (ha : ∀ j, (∑ i, a i * Differential.deriv^[i.val] (f j)) = 0) :
    ∀ i, a i = 0 := by
  let M : Matrix (Fin n) (Fin n) E := fun i j => Differential.deriv^[i.val] (f j)
  have hc' : LinearIndependent E M.col := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    apply column_aux hc f hi b
    intro i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.col,Matrix.transpose_apply,M] using congrFun hb i
  have hM := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hc')
  apply Fintype.linearIndependent_iff.mp (Matrix.linearIndependent_rows_of_isUnit hM) a
  funext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.row,M] using ha j

end
end BinomialPowerSums.SeedDual
