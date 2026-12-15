import BinomialPowerSums.ThirdOrderConcomitant
import BinomialPowerSums.DifferentialAffineMatrix

/-!
# The affine companion system of a third-order equation

The last coordinate records the explicit inhomogeneous term.  These
identities allow an actual particular solution to be placed in the same
fundamental matrix as a homogeneous basis.
-/

namespace BinomialPowerSums.ThirdOrderAffine

open ThirdConcomitant DifferentialMatrix
open scoped Differential Matrix
noncomputable section

variable {F : Type*} [Field F]

def system (a : Fin 4 → F) : Matrix (Fin 3) (Fin 3) F :=
  ![![0, 1, 0], ![0, 0, 1], ![-a 0 / a 3, -a 1 / a 3, -a 2 / a 3]]

def forcing (a : Fin 4 → F) (b : F) : Fin 3 → F := ![0, 0, b / a 3]

theorem system_map {G : Type*} [Field G] (f : F →+* G) (a : Fin 4 → F) :
    (system a).map f = system (fun i => f (a i)) := by
  ext i j
  change f (system a i j) = system (fun k => f (a k)) i j
  fin_cases i <;> fin_cases j <;> simp [system]

variable [Differential F]

theorem jet_equation (a : Fin 4 → F) (ha : a 3 ≠ 0) (y b : F)
    (hy : equation a y = b) :
    (fun i => (jet y i)′) = system a *ᵥ jet y + forcing a b := by
  funext i
  fin_cases i
  · simp [system, forcing, jet, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [system, forcing, jet, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp only [equation] at hy
    simp [system, forcing, jet, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    field_simp [ha]
    linear_combination hy

theorem homogeneous_jet_equation (a : Fin 4 → F) (ha : a 3 ≠ 0) (y : F)
    (hy : equation a y = 0) :
    (fun i => (jet y i)′) = system a *ᵥ jet y := by
  have hzero : forcing a (0 : F) = 0 := by
    funext i
    fin_cases i <;> simp [forcing]
  simpa only [hzero, add_zero] using jet_equation a ha y 0 hy

end
end BinomialPowerSums.ThirdOrderAffine
