import BinomialPowerSums.AffineKatzOda
import BinomialPowerSums.FaceCohomologyComparison

/-! # The connecting class with the face boundary

In the absolute coordinate frame dz, dx₁, …, a coefficient must vanish
on each face whose spatial direction is absent from its wedge.
Projection and the dz coefficient preserve these face conditions.
Consequently the discrepancy between two absolute lifts is a boundary
in the relative-to-faces complex itself.
-/

namespace BinomialPowerSums.AffineKatzOda
noncomputable section
set_option backward.isDefEq.respectTransparency false
open RelativeTopDeRham RelativePeriodAlgebra ParameterCotangent
  ProductLogResidue.SplitLaurent PeriodSubquotient
open scoped ExteriorAlgebra
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
attribute [local instance 2500] rationalTower
local notation "K" => RatFunc ℚ
variable {d k t c : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d)

/-- Absolute wedge coefficients with vanishing traces on the cube faces. -/
abbrev AbsoluteRelativeForms (k : ℕ) :=
  relativeCoordinateForms ℚ (fun j : Fin c => (e (.inr j)).succ) (fun j => RelativeTopDeRham.coordinate B (.inr j)) k

private theorem chart_tangent (i : Fin (d+1)) (j : Fin c) (h : i ≠ (e (.inr j)).succ) :
    frameDerivative (chartFrame B e) i (RelativeTopDeRham.coordinate B (.inr j)) = 0 := by
  induction i using Fin.cases with
  | zero =>
    rw [absoluteFrame_parameter]
    exact parameter_coordinate _ _
  | succ i =>
    rw [absoluteFrame_spatial,spatialFrame_deriv]
    exact frame_tangent_coordinate B e i j (fun he => h (congrArg Fin.succ he))

/-- The absolute exterior differential acting on the face-vanishing coefficients. -/
abbrev absoluteRelativeD (k : ℕ) : AbsoluteRelativeForms B e k →ₗ[ℚ] AbsoluteRelativeForms B e (k+1) :=
  relativeCoordinateD _ _ _ (chart_tangent B e) k

theorem absoluteRelativeD_squared (w : AbsoluteRelativeForms B e k) :
    absoluteRelativeD B e (k+1) (absoluteRelativeD B e k w) = 0 :=
  relativeCoordinateD_squared _ (chartFrame_commute B e) _ _ (chart_tangent B e) w

/-- Dropping the dz terms gives a relative-to-faces form over the parameter field. -/
def tangentForm (w : AbsoluteRelativeForms B e k) : FrameForms B e k :=
  ⟨fun s => w.val (tangentTuple s), fun s j h => w.prop (tangentTuple s) j (fun i he => h i (Fin.succ_injective _ he))⟩

/-- The dz coefficient still vanishes on the faces absent from its wedge. -/
def normalForm (w : AbsoluteRelativeForms B e (k+1)) : FrameForms B e k :=
  ⟨fun s => w.val (normalTuple s), fun s j h => w.prop (normalTuple s) j (fun i => Fin.cases
    (Fin.succ_ne_zero _).symm (fun i he => h i (Fin.succ_injective _ he)) i)⟩

/-- Every relative form admits an absolute lift respecting the face conditions. -/
def relativeLift (w : FrameForms B e k) : AbsoluteRelativeForms B e k := by
  classical
  refine ⟨spatialLift w.val, ?_⟩
  intro s j h
  by_cases hs : ∃ u, tangentTuple u = s
  · obtain ⟨u,rfl⟩ := hs
    rw [spatialLift_tangent]
    exact w.prop u j (fun i he => h i (congrArg Fin.succ he))
  · rw [spatialLift, dif_neg hs]
    exact dvd_zero _

@[simp] theorem tangentForm_lift (w : FrameForms B e k) : tangentForm B e (relativeLift B e w) = w := by
  apply Subtype.ext
  funext s
  exact spatialLift_tangent w.val s

theorem tangentForm_d (w : AbsoluteRelativeForms B e k) :
    tangentForm B e (absoluteRelativeD B e k w) = frameD B e k (tangentForm B e w) := by
  apply Subtype.ext
  funext s
  change coordinateD (frameDerivative (chartFrame B e)) w.val (tangentTuple s) = _
  rw [tangent_d]
  change (∑ i : Fin (k+1), (-1:ℤ)^i.val • frameDerivative (spatialFrame B e) (s i) _) = _
  simp only [spatialFrame_deriv]
  rfl

/-- For an arbitrary positive-degree lift, its dz coefficient corrects the
result by a coboundary in the relative-to-faces complex. -/
theorem normalForm_d (w : AbsoluteRelativeForms B e (k+1)) :
    normalForm B e (absoluteRelativeD B e (k+1) w) =
      (frameDegreeConnection B e (k+1)).deriv (tangentForm B e w) - frameD B e k (normalForm B e w) := by
  apply Subtype.ext
  funext s
  change coordinateD (frameDerivative (chartFrame B e)) w.val (normalTuple s) = _
  rw [normal_d]
  change _ - (∑ i : Fin (k+1), (-1:ℤ)^i.val • frameDerivative (spatialFrame B e) (s i) _) = _
  simp only [spatialFrame_deriv]
  rfl

/-- On functions there is no lower-degree dz term: the connecting
coefficient of every absolute representative is the parameter derivative itself. -/
theorem normalForm_d_zero (w : AbsoluteRelativeForms B e 0) :
    normalForm B e (absoluteRelativeD B e 0 w) =
      (frameDegreeConnection B e 0).deriv (tangentForm B e w) := by
  apply Subtype.ext
  funext s
  change (∑ i : Fin 1, (-1:ℤ)^i.val • frameDerivative (chartFrame B e) (normalTuple s i)
    (w.val (omitDirection (normalTuple s) i))) = _
  rw [Fin.sum_univ_one, omit_normal_zero]
  change (1:ℤ) • frameDerivative (chartFrame B e) 0 (w.val (tangentTuple s)) = _
  rw [one_smul, absoluteFrame_parameter]
  rfl

/-- Degree zero and all higher degrees share the same formula on the distinguished lift. -/
theorem normalForm_d_lift (v : FrameForms B e k) :
    normalForm B e (absoluteRelativeD B e k (relativeLift B e v)) = (frameDegreeConnection B e k).deriv v := by
  apply Subtype.ext
  funext s
  exact normal_d_spatialLift _ _ _ v.val s

private theorem frameD_sq (v : FrameForms B e k) : frameD B e (k+1) (frameD B e k v) = 0 :=
  relativeCoordinateD_squared _ (fun _ _ => fiber_fiber_commute _ _ _) _ _ _ v

/-- Cycles modulo relative-to-faces boundaries in degree k+1. -/
abbrev RelativeCohom (k : ℕ) := FaceStratumCech.LinearCohom (frameD B e k) (frameD B e (k+1))

abbrev relativeHConnection (k : ℕ) : Connection K (RelativeCohom B e k) :=
  cohomologyConnection _ _ _ _ _ (frameD_horizontal B e k) (frameD_horizontal B e (k+1))

/-- The infinitesimal Gauss–Manin connecting class evaluated on **any**
absolute face-vanishing lift is the existing differential-module connection
on relative de Rham cohomology. -/
theorem connectingClass_eq_parameter (v : LinearMap.ker (frameD B e (k+1)))
    (w : AbsoluteRelativeForms B e (k+1)) (hw : tangentForm B e w = v.1) :
    ∃ h : frameD B e (k+1) (normalForm B e (absoluteRelativeD B e (k+1) w)) = 0,
      (Submodule.Quotient.mk (⟨_,h⟩ : LinearMap.ker (frameD B e (k+1))) : RelativeCohom B e k) =
        (relativeHConnection B e k).deriv (Submodule.Quotient.mk v) := by
  have hv : frameD B e (k+1) ((frameDegreeConnection B e (k+1)).deriv v.1) = 0 :=
    (frameD_horizontal B e (k+1)).ker_stable v.1 v.2
  refine ⟨?_,?_⟩
  · rw [normalForm_d, hw, map_sub, hv, frameD_sq, sub_zero]
  · change Submodule.Quotient.mk _ = Submodule.Quotient.mk (⟨_,hv⟩ : LinearMap.ker (frameD B e (k+1)))
    apply (Submodule.Quotient.eq' _).mpr
    refine ⟨normalForm B e w,?_⟩
    change _ = -(normalForm B e (absoluteRelativeD B e (k+1) w)) + _
    rw [normalForm_d,hw]
    abel

/-- In top degree the original divergence quotient carries this same
connecting map, for every absolute representative and every coordinate order. -/
theorem openTop_connectingClass {n : ℕ} (e : Index t c ≃ Fin (n+1))
    (w : AbsoluteRelativeForms B e (n+1)) :
    affineTopCohomologyEquiv B e
        (Submodule.Quotient.mk (normalForm B e (absoluteRelativeD B e (n+1) w))) =
      (openConnection B).deriv (affineTopCohomologyEquiv B e (Submodule.Quotient.mk (tangentForm B e w))) := by
  calc
    _ = affineTopCohomologyEquiv B e ((topCohomologyConnection B e).deriv
        (Submodule.Quotient.mk (tangentForm B e w))) := by
      apply congrArg (affineTopCohomologyEquiv B e)
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk ((frameDegreeConnection B e (n+1)).deriv _)
      apply (Submodule.Quotient.eq' _).mpr
      refine ⟨normalForm B e w,?_⟩
      rw [normalForm_d]
      abel
    _ = _ := affineTopCohomologyEquiv_horizontal B e _


end
end BinomialPowerSums.AffineKatzOda
