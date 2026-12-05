import BinomialPowerSums.PeriodCubicalStokes
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Period evaluation on the normalized torus–cube parameter box

The source is the space of smooth top-degree densities modulo derivatives
of smooth relative primitives. A density is written in the ordered coordinate
frame; its extension outside the closed parameter box is immaterial.
-/

namespace BinomialPowerSums.HarmonicPeriods.RelativeBox

open MeasureTheory Set ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

def domain (d : ℕ) := Icc (0 : BoxParameter d) 1

/-- Smooth complex densities near the closed unit box. -/
def smoothDensities (d : ℕ) : Submodule ℂ (BoxParameter d → ℂ) where
  carrier := {f | ∀ x ∈ domain d, ContDiffAt ℝ ∞ f x}
  zero_mem' := fun _ _ ↦ contDiffAt_const
  add_mem' hf hg x hx := (hf x hx).add (hg x hx)
  smul_mem' z _ hf x hx := (hf x hx).const_smul z

/-- A relative primitive, before taking its exterior derivative. -/
structure Primitive (n : ℕ) (angular : Finset (Fin (n+1))) where
  form : BoxForm n
  smooth : ∀ x ∈ domain (n+1), ContDiffAt ℝ ∞ form x
  periodic : ∀ i ∈ angular, ∀ x : BoxParameter (n+1), form (x+coordinateFrame i) = form x
  relative : ∀ i ∉ angular, ∀ x ∈ domain n,
    form (i.insertNth 0 x) (i.removeNth coordinateFrame) = 0 ∧
    form (i.insertNth 1 x) (i.removeNth coordinateFrame) = 0

/-- The genuine exterior derivative of a relative primitive in the coordinate frame. -/
def Primitive.derivative {n : ℕ} {angular : Finset (Fin (n+1))} (η : Primitive n angular) :
    smoothDensities (n+1) := by
  refine ⟨fun x ↦ extDeriv η.form x coordinateFrame, ?_⟩
  intro x hx
  let E := BoxParameter (n+1)
  exact ((ContinuousAlternatingMap.apply ℝ E ℂ coordinateFrame).contDiff.contDiffAt.comp x
    ((alternatizeUncurryFinCLM ℝ E ℂ).contDiff.contDiffAt.comp x
      ((η.smooth x hx).fderiv_right (by simp))))

/-- Top-degree boundaries consist of exterior derivatives. The congruence on
representatives also identifies densities that agree throughout the box. In
dimension zero there are no primitives. -/
def relations : (d : ℕ) → Finset (Fin d) → Set (smoothDensities d)
  | 0, _ => {f | ∀ x ∈ domain 0, f.1 x = 0}
  | n+1, angular => {f | ∃ η : Primitive n angular,
    EqOn f.1 η.derivative.1 (domain (n+1))}

def boundaries (d : ℕ) (angular : Finset (Fin d)) : Submodule ℂ (smoothDensities d) :=
  Submodule.span ℂ (relations d angular)

/-- Analytic relative classes of top densities on the parameter box. -/
abbrev Classes (d : ℕ) (angular : Finset (Fin d)) := smoothDensities d ⧸ boundaries d angular

private theorem integrable_density {d : ℕ} (f : smoothDensities d) :
    IntegrableOn f.1 (domain d) :=
  ContinuousOn.integrableOn_compact isCompact_Icc (fun x hx ↦
    (f.property x hx).continuousAt.continuousWithinAt)

/-- Integration of smooth density representatives. -/
def integrate (d : ℕ) : smoothDensities d →ₗ[ℂ] ℂ where
  toFun f := ∫ x in domain d, f.1 x
  map_add' f g := integral_add (integrable_density f) (integrable_density g)
  map_smul' z f := integral_smul z f.1

theorem boundaries_le_ker (d : ℕ) (angular : Finset (Fin d)) :
    boundaries d angular ≤ LinearMap.ker (integrate d) := by
  apply Submodule.span_le.mpr
  intro f hf
  change (∫ x in domain d, f.1 x) = 0
  cases d with
  | zero =>
    rw [setIntegral_congr_fun (show MeasurableSet (domain _) from measurableSet_Icc) (show EqOn f.1 0 (domain 0) from fun x hx ↦ hf x hx)]
    simp
  | succ n =>
    obtain ⟨η, hη⟩ := hf
    rw [setIntegral_congr_fun (show MeasurableSet (domain _) from measurableSet_Icc) hη]
    exact integral_exteriorDerivative_torus_cube_eq_zero η.form angular
      (fun x hx ↦ (η.smooth x hx).of_le (by simp)) η.periodic η.relative

/-- The normalized chain defines a complex-linear map on relative classes. -/
def period (d : ℕ) (angular : Finset (Fin d)) : Classes d angular →ₗ[ℂ] ℂ :=
  (boundaries d angular).liftQ (integrate d) (boundaries_le_ker d angular)

@[simp] theorem period_mk (d : ℕ) (angular : Finset (Fin d)) (f : smoothDensities d) :
    period d angular (Submodule.Quotient.mk f) = ∫ x in domain d, f.1 x := rfl

/-- The class of every exterior derivative of an admissible primitive vanishes. -/
theorem derivative_class_eq_zero {n : ℕ} {angular : Finset (Fin (n+1))}
    (η : Primitive n angular) : (Submodule.Quotient.mk η.derivative : Classes (n+1) angular) = 0 :=
by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (show η.derivative ∈ relations (n+1) angular from ⟨η, fun _ _ ↦ rfl⟩)

end

end BinomialPowerSums.HarmonicPeriods.RelativeBox
