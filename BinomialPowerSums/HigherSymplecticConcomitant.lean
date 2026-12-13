import BinomialPowerSums.EtaleDerivations
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The alternating concomitant of a fourth-order scalar equation

The differential identities are stated without a Galois-theoretic
assumption. A nonzero leading concomitant coefficient gives a
nondegenerate alternating form, and three checked coefficient identities
make its value constant on pairs of solutions.
-/

namespace BinomialPowerSums.FourthConcomitant

open scoped Differential
noncomputable section

variable {F : Type*} [Field F]

def pairing (h u k : F) : LinearMap.BilinForm F (Fin 4 → F) :=
  Matrix.toBilin' !![0,k,u,h; -k,0,-h,0; -u,h,0,0; -h,0,0,0]

theorem pairing_apply (h u k : F) (a b : Fin 4 → F) :
    pairing h u k a b =
      h*(a 0*b 3-a 3*b 0-a 1*b 2+a 2*b 1) +
      u*(a 0*b 2-a 2*b 0) + k*(a 0*b 1-a 1*b 0) := by
  simp [pairing,Matrix.toBilin'_apply,Fin.sum_univ_succ]
  ring

theorem pairing_alternating (h u k : F) : (pairing h u k).IsAlt := by
  intro a
  rw [pairing_apply]
  ring

theorem pairing_skew (h u k : F) (a b : Fin 4 → F) :
    pairing h u k a b = -(pairing h u k b a) := by
  rw [pairing_apply,pairing_apply]
  ring

theorem pairing_nondegenerate {h u k : F} (hh : h ≠ 0) :
    (pairing h u k).Nondegenerate := by
  have hleft (a : Fin 4 → F) (ha : ∀ b, pairing h u k a b = 0) : a = 0 := by
    have h₀ := ha ![0,0,0,1]
    have h₁ := ha ![0,0,1,0]
    have h₂ := ha ![0,1,0,0]
    have h₃ := ha ![1,0,0,0]
    simp [pairing_apply] at h₀ h₁ h₂ h₃
    have a₀ : a 0 = 0 := h₀.resolve_left hh
    have a₁ : a 1 = 0 := (mul_eq_zero.mp (show h*a 1 = 0 by
      linear_combination -h₁+u*a₀)).resolve_left hh
    have a₂ : a 2 = 0 := (mul_eq_zero.mp (show h*a 2 = 0 by
      linear_combination h₂-k*a₀)).resolve_left hh
    have a₃ : a 3 = 0 := (mul_eq_zero.mp (show h*a 3 = 0 by
      linear_combination -h₃-u*a₂-k*a₁)).resolve_left hh
    funext i
    fin_cases i <;> assumption
  refine ⟨hleft,?_⟩
  intro b hb
  apply hleft b
  intro a
  rw [pairing_skew,hb,neg_zero]

variable [Differential F]

def jet (y : F) : Fin 4 → F := ![y,y′,y′′,y′′′]

def equation (p : Fin 5 → F) (y : F) : F :=
  p 0*y + p 1*y′ + p 2*y′′ + p 3*y′′′ + p 4*y′′′′

/-- The derivative of the concomitant before imposing the equation. -/
theorem derivative_identity (p : Fin 5 → F) (h k y z : F) :
    p 4 * (pairing h h′ k (jet y) (jet z))′ =
      h*(y*equation p z-equation p y*z) +
      (2*h′*p 4-h*p 3)*(y*z′′′-y′′′*z) +
      ((h′′+k)*p 4-h*p 2)*(y*z′′-y′′*z) +
      (k′*p 4-h*p 1)*(y*z′-y′*z) := by
  simp [pairing_apply,jet,equation,Derivation.leibniz,smul_eq_mul]
  ring

/-- A checked fourth-order self-duality identity makes the pairing of
two actual solutions a differential constant. -/
theorem derivative_eq_zero (p : Fin 5 → F) {h k y z : F}
    (hp : p 4 ≠ 0)
    (h₃ : 2*h′*p 4 = h*p 3)
    (h₂ : (h′′+k)*p 4 = h*p 2)
    (h₁ : k′*p 4 = h*p 1)
    (hy : equation p y = 0) (hz : equation p z = 0) :
    (pairing h h′ k (jet y) (jet z))′ = 0 := by
  apply mul_left_cancel₀ hp
  rw [mul_zero,derivative_identity,hy,hz,h₃,h₂,h₁]
  ring

end
end BinomialPowerSums.FourthConcomitant
