import BinomialPowerSums.EtaleDerivations
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A symmetric concomitant for a third-order scalar equation

The identities in this file are direct differential identities. Three
coefficient relations make a nondegenerate symmetric bilinear form
horizontal on the full solution space of a third-order equation.
-/

namespace BinomialPowerSums.ThirdConcomitant

open scoped Differential
noncomputable section

variable {F : Type*} [Field F]

def pairing (h k l : F) : LinearMap.BilinForm F (Fin 3 → F) :=
  Matrix.toBilin' !![l,k,h; k,-h,0; h,0,0]

theorem pairing_apply (h k l : F) (a b : Fin 3 → F) :
    pairing h k l a b =
      h*(a 0*b 2-a 1*b 1+a 2*b 0) +
      k*(a 0*b 1+a 1*b 0) + l*a 0*b 0 := by
  simp [pairing,Matrix.toBilin'_apply,Fin.sum_univ_succ]
  ring

theorem pairing_symmetric (h k l : F) (a b : Fin 3 → F) :
    pairing h k l a b = pairing h k l b a := by
  rw [pairing_apply,pairing_apply]
  ring

theorem pairing_determinant (h k l : F) : (pairing h k l).toMatrix'.det = h^3 := by
  simp [pairing,Matrix.det_fin_three]
  ring

theorem pairing_nondegenerate {h k l : F} (hh : h ≠ 0) :
    (pairing h k l).Nondegenerate := by
  have hleft (a : Fin 3 → F) (ha : ∀ b, pairing h k l a b = 0) : a = 0 := by
    have h₀ := ha ![0,0,1]
    have h₁ := ha ![0,1,0]
    have h₂ := ha ![1,0,0]
    simp [pairing_apply] at h₀ h₁ h₂
    have a₀ : a 0 = 0 := h₀.resolve_left hh
    have a₁ : a 1 = 0 := (mul_eq_zero.mp (show h*a 1 = 0 by
      linear_combination -h₁+k*a₀)).resolve_left hh
    have a₂ : a 2 = 0 := (mul_eq_zero.mp (show h*a 2 = 0 by
      linear_combination h₂-k*a₁-l*a₀)).resolve_left hh
    funext i
    fin_cases i <;> assumption
  refine ⟨hleft,?_⟩
  intro b hb
  apply hleft b
  intro a
  rw [pairing_symmetric,hb]

variable [Differential F]

def jet (y : F) : Fin 3 → F := ![y,y′,y′′]

def equation (p : Fin 4 → F) (y : F) : F :=
  p 0*y + p 1*y′ + p 2*y′′ + p 3*y′′′

theorem derivative_identity (p : Fin 4 → F) (h k l y z : F) :
    p 3 * (pairing h k l (jet y) (jet z))′ =
      h*(y*equation p z+equation p y*z) +
      ((h′+k)*p 3-h*p 2)*(y*z′′+y′′*z) +
      (2*k-h′)*p 3*y′*z′ +
      ((k′+l)*p 3-h*p 1)*(y*z′+y′*z) +
      (l′*p 3-2*h*p 0)*y*z := by
  simp [pairing_apply,jet,equation,Derivation.leibniz,smul_eq_mul]
  ring

theorem derivative_eq_zero (p : Fin 4 → F) {h k l y z : F}
    (hp : p 3 ≠ 0)
    (hh : h′ = 2*k)
    (h₂ : (h′+k)*p 3 = h*p 2)
    (h₁ : (k′+l)*p 3 = h*p 1)
    (h₀ : l′*p 3 = 2*h*p 0)
    (hy : equation p y = 0) (hz : equation p z = 0) :
    (pairing h k l (jet y) (jet z))′ = 0 := by
  apply mul_left_cancel₀ hp
  rw [mul_zero,derivative_identity,hy,hz,h₂,h₁,h₀,hh]
  ring

end
end BinomialPowerSums.ThirdConcomitant
