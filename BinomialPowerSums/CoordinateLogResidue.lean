import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The residue sequence in a normal-crossing coordinate chart

Write the coordinates as (x,y) and retain the logarithmic differential
(d\log y) throughout. Adding (d\log x) to the regular complex in the
(x)-direction has quotient the shifted logarithmic complex on (x=0).
The formulas below use a coefficient algebra with a tangential derivation.
For (K[y]) and (y∂/∂y) they give the two coordinate axes in the affine plane.
-/

namespace BinomialPowerSums.CoordinateLogResidue

open Polynomial

noncomputable section

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- Tangential differentiation acts on the coefficients of powers of the
normal coordinate (x). -/
def tangent (δ : Derivation K B B) : Derivation K B[X] B[X] :=
  PolynomialModule.equivPolynomialSelf.compDer δ.mapCoeffs

@[simp] theorem coeff_tangent (δ : Derivation K B B) (p : B[X]) (n : ℕ) :
    (tangent δ p).coeff n = δ (p.coeff n) := rfl

@[simp] theorem tangent_X (δ : Derivation K B B) : tangent δ X = 0 := by
  ext n
  simp [coeff_X]
  split_ifs <;> simp

theorem tangent_derivative (δ : Derivation K B B) (p : B[X]) :
    tangent δ (derivative p) = derivative (tangent δ p) := by
  ext n
  simp [coeff_derivative, Derivation.leibniz, mul_comm]

/-- In top degree, replacing (dx) by (x\,d\log x) multiplies the coefficient by (x). -/
def includeTwo : B[X] →ₗ[B] B[X] := Algebra.lmul B B[X] X

/-- In degree one, only the coefficient of the normal differential is multiplied by (x). -/
def includeOne : B[X] × B[X] →ₗ[B] B[X] × B[X] := includeTwo.prodMap LinearMap.id

/-- Residue of a top form in the logarithmic basis. -/
def residueTwo : B[X] →ₗ[B] B := lcoeff B 0

/-- Residue of (a\,d\log x+b\,d\log y) is (a(0,y)). -/
def residueOne : B[X] × B[X] →ₗ[B] B := residueTwo.comp (LinearMap.fst B _ _)

@[simp] theorem includeTwo_apply (p : B[X]) : includeTwo p = X * p := rfl

@[simp] theorem includeOne_apply (p : B[X] × B[X]) : includeOne p = (X * p.1, p.2) := rfl

@[simp] theorem residueTwo_apply (p : B[X]) : residueTwo p = p.coeff 0 := rfl

@[simp] theorem residueOne_apply (p : B[X] × B[X]) : residueOne p = p.1.coeff 0 := rfl

/-- Short exact residue sequence in degree two. -/
theorem top_exact :
    Function.Injective (includeTwo (B := B)) ∧ Function.Surjective (residueTwo (B := B)) ∧
    LinearMap.range (includeTwo (B := B)) = LinearMap.ker residueTwo := by
  refine ⟨?_, fun b => ⟨C b, coeff_C_zero⟩, ?_⟩
  · intro p q hp
    ext n
    simpa only [includeTwo_apply, coeff_X_mul] using congrArg (fun f : B[X] => f.coeff (n+1)) hp
  · ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact coeff_X_mul_zero q
    · intro hp
      obtain ⟨q, hq⟩ := X_dvd_iff.mpr (show p.coeff 0 = 0 from hp)
      exact ⟨q, hq.symm⟩

/-- Short exact residue sequence in degree one. -/
theorem one_exact :
    Function.Injective (includeOne (B := B)) ∧ Function.Surjective (residueOne (B := B)) ∧
    LinearMap.range (includeOne (B := B)) = LinearMap.ker residueOne := by
  refine ⟨?_, fun b => ⟨(C b, 0), coeff_C_zero⟩, ?_⟩
  · intro p q hp
    have h1 := congrArg (fun z : B[X] × B[X] => z.1) hp
    have h2 := congrArg (fun z : B[X] × B[X] => z.2) hp
    exact Prod.ext (top_exact.1 h1) h2
  · ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact coeff_X_mul_zero q.1
    · intro hp
      obtain ⟨q, hq⟩ := X_dvd_iff.mpr (show p.1.coeff 0 = 0 from hp)
      exact ⟨(q, p.2), Prod.ext hq.symm rfl⟩

/-- Regular differential of a function in the basis (dx,d\log y). -/
def regularD0 (δ : Derivation K B B) (p : B[X]) := (derivative p, tangent δ p)

/-- Logarithmic differential of a function in the basis (d\log x,d\log y). -/
def logD0 (δ : Derivation K B B) (p : B[X]) := (X * derivative p, tangent δ p)

/-- Differential of a one-form in the basis (dx,d\log y). -/
def regularD1 (δ : Derivation K B B) (p : B[X] × B[X]) := derivative p.2 - tangent δ p.1

/-- Differential of a one-form in the basis (d\log x,d\log y). -/
def logD1 (δ : Derivation K B B) (p : B[X] × B[X]) := X * derivative p.2 - tangent δ p.1

theorem regular_complex (δ : Derivation K B B) (p : B[X]) : regularD1 δ (regularD0 δ p) = 0 := by
  simp [regularD1, regularD0, tangent_derivative]

theorem log_complex (δ : Derivation K B B) (p : B[X]) : logD1 δ (logD0 δ p) = 0 := by
  simp [logD1, logD0, Derivation.leibniz, smul_eq_mul, tangent_derivative]

theorem include_d0 (δ : Derivation K B B) (p : B[X]) : includeOne (regularD0 δ p) = logD0 δ p :=
  rfl

theorem include_d1 (δ : Derivation K B B) (p : B[X] × B[X]) :
    includeTwo (regularD1 δ p) = logD1 δ (includeOne p) := by
  simp [regularD1, logD1, Derivation.leibniz, smul_eq_mul, mul_sub]

theorem residue_d0 (δ : Derivation K B B) (p : B[X]) : residueOne (logD0 δ p) = 0 :=
  coeff_X_mul_zero _

/-- The residue intertwines the logarithmic differential with the *negative*
of the differential on the divisor, as required by the shift by one. -/
theorem residue_d1 (δ : Derivation K B B) (p : B[X] × B[X]) :
    residueTwo (logD1 δ p) = -δ (residueOne p) := by
  simp [logD1]

/-- Residue identifies the newly introduced degree-one filtration layer with
functions on the divisor. -/
def gradedOneEquiv : ((B[X] × B[X]) ⧸ LinearMap.range (includeOne (B := B))) ≃ₗ[B] B :=
  (Submodule.quotEquivOfEq _ _ (one_exact (B := B)).2.2).trans
    ((residueOne (B := B)).quotKerEquivOfSurjective (one_exact (B := B)).2.1)

/-- In degree two the new filtration layer consists of logarithmic one-forms
on the divisor, expressed in the tangential volume basis. -/
def gradedTwoEquiv : (B[X] ⧸ LinearMap.range (includeTwo (B := B))) ≃ₗ[B] B :=
  (Submodule.quotEquivOfEq _ _ (top_exact (B := B)).2.2).trans
    ((residueTwo (B := B)).quotKerEquivOfSurjective (top_exact (B := B)).2.1)

@[simp] theorem gradedOneEquiv_mk (p : B[X] × B[X]) :
    gradedOneEquiv ((LinearMap.range (includeOne (B := B))).mkQ p) = residueOne p := rfl

@[simp] theorem gradedTwoEquiv_mk (p : B[X]) :
    gradedTwoEquiv ((LinearMap.range (includeTwo (B := B))).mkQ p) = residueTwo p := rfl

/-- On the associated graded, the residue isomorphisms transport the shifted
tangential differential. Its formula on representatives identifies it with
the differential induced by the logarithmic complex. -/
def gradedDifferential (δ : Derivation K B B) :
    ((B[X] × B[X]) ⧸ LinearMap.range (includeOne (B := B))) →ₗ[K] (B[X] ⧸ LinearMap.range (includeTwo (B := B))) :=
  ((gradedTwoEquiv (B := B)).symm.toLinearMap.restrictScalars K).comp
    ((-δ.toLinearMap).comp ((gradedOneEquiv (B := B)).toLinearMap.restrictScalars K))

theorem gradedDifferential_mk (δ : Derivation K B B) (p : B[X] × B[X]) :
    gradedDifferential δ ((LinearMap.range (includeOne (B := B))).mkQ p) =
      (LinearMap.range (includeTwo (B := B))).mkQ (logD1 δ p) := by
  apply (gradedTwoEquiv (B := B)).injective
  change gradedTwoEquiv (gradedTwoEquiv.symm (-δ (residueOne p))) = residueTwo (logD1 δ p)
  rw [LinearEquiv.apply_symm_apply, residue_d1]

/-- Tangential logarithmic derivative for the coordinate divisor (y=0). -/
def yEuler : Derivation K K[X] K[X] := (X : K[X]) • derivative'

@[simp] theorem yEuler_apply (p : K[X]) : yEuler p = X * derivative p := rfl

/-- In the two-axis chart one obtains the shifted complex on the line (x=0)
with its residual divisor (y=0). -/
theorem axes_residue_differential (p : K[X][X] × K[X][X]) :
    residueTwo (logD1 (yEuler (K := K)) p) = -(X * derivative (residueOne p)) :=
  residue_d1 yEuler p

section Parameter

variable {R : Type*} [CommRing R] [Algebra R B]

/-- A base connection acts coefficientwise with respect to the normal
variable, so restriction to the divisor commutes with its action. -/
theorem residueTwo_parameter (baseD : Derivation R B B) (p : B[X]) :
    residueTwo (tangent baseD p) = baseD (residueTwo p) := rfl

theorem residueOne_parameter (baseD : Derivation R B B) (p : B[X] × B[X]) :
    residueOne (tangent baseD p.1, tangent baseD p.2) = baseD (residueOne p) := rfl

theorem tangent_commute (baseD : Derivation R B B) (δ : Derivation K B B)
    (h : Function.Commute baseD δ) : Function.Commute (tangent baseD) (tangent δ) := by
  intro p
  ext i
  exact h (p.coeff i)

/-- A base derivation commuting with the tangential derivative acts on the
logarithmic complex by a chain map. -/
theorem parameter_logD1 (baseD : Derivation R B B) (δ : Derivation K B B)
    (h : Function.Commute baseD δ) (p : B[X] × B[X]) :
    tangent baseD (logD1 δ p) = logD1 δ (tangent baseD p.1, tangent baseD p.2) := by
  simp [logD1, Derivation.leibniz, tangent_derivative, tangent_commute baseD δ h p.1]

theorem parameter_logD0 (baseD : Derivation R B B) (δ : Derivation K B B)
    (h : Function.Commute baseD δ) (p : B[X]) :
    (tangent baseD (logD0 δ p).1, tangent baseD (logD0 δ p).2) = logD0 δ (tangent baseD p) := by
  simp [logD0, Derivation.leibniz, tangent_derivative, tangent_commute baseD δ h p]

end Parameter

/-- Over a differential coefficient field, the parameter derivative commutes
with the tangential Euler operator of the actual two-axis chart. -/
theorem axes_parameter_commute [Differential K] :
    Function.Commute (Differential.mapCoeffs (A := K)) (yEuler (K := K)) := by
  intro p
  rw [yEuler_apply, Derivation.leibniz, Differential.mapCoeffs_X, smul_zero, add_zero,
    smul_eq_mul, yEuler_apply]
  congr 1
  ext n
  simp [coeff_derivative, Derivation.leibniz, mul_comm]

end
end BinomialPowerSums.CoordinateLogResidue
