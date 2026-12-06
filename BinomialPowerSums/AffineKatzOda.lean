import BinomialPowerSums.ParameterKatzOda

/-! # The Katz–Oda connection on polar period charts

The torus and cube coordinates and the base parameter give an absolute
coframe. The absolute de Rham connecting class on this chart acts by
the parameter connection used in every affine period block, including
the relative forms vanishing on its chosen faces.
-/

namespace BinomialPowerSums.AffineKatzOda
noncomputable section
open KaehlerDifferential RelativePeriodAlgebra RelativeTopDeRham ParameterCotangent
  ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ
variable {d k t c : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d)

/-- Rational scalar multiplication is compatible with the parameter-field action. -/
theorem rationalTower (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra K S] : IsScalarTower ℚ K S := by
  first
  | exact IsScalarTower.rat
  | exact IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := K) (A := S) (Subsingleton.elim _ _)
  | constructor
    intro q r a
    rw [RatFunc.smul_eq_C_mul]
    simp only [Algebra.smul_def, map_mul, mul_assoc]
    have h : (algebraMap K S).comp RatFunc.C = algebraMap ℚ S := Subsingleton.elim _ _
    rw [show algebraMap K S (RatFunc.C q) = algebraMap ℚ S q from RingHom.congr_fun h q]

attribute [local instance 2500] rationalTower

/-- The ordered spatial cotangent basis on the given polar open. -/
abbrev spatialFrame := (cotangentBasis B).reindex e

/-- The relative spatial vector fields are the localized ordinary partials. -/
theorem spatialFrame_deriv (i : Fin d) (a : OpenRing B) :
    frameDerivative (spatialFrame B e) i a = fiberDerivative (polarPolynomial B) (e.symm i) a := by
  change ((cotangentBasis B).reindex e).repr (D K (OpenRing B) a) i = _
  rw [Module.Basis.repr_reindex_apply]
  exact cotangent_coord_D B _ _

/-- The spatial frame together with the actual absolute differential dz. -/
abbrev chartFrame : Module.Basis (Fin (d+1)) (OpenRing B) Ω[OpenRing B⁄ℚ] := absoluteFrame (S := OpenRing B) (parameterDerivative (polarPolynomial B))
  (parameter_algebraMap (polarPolynomial B)) (spatialFrame B e)

/-- All dual fields of the absolute chart commute, including the parameter
direction across the spatial partials of the localized polar ring. -/
theorem chartFrame_commute : ∀ i j, Function.Commute
    (frameDerivative (chartFrame B e) i) (frameDerivative (chartFrame B e) j) := by
  apply absoluteFrame_commute
  · intro i a
    rw [spatialFrame_deriv, spatialFrame_deriv]
    exact parameter_fiber_commute _ _ _
  · intro i j a
    simp only [spatialFrame_deriv]
    exact fiber_fiber_commute _ _ _ _

/-- The absolute differential is the exterior Kähler differential on
every a₀ da₁∧⋯∧daₖ, with all differentials relative to ℚ. -/
theorem absolute_d_generator (a : OpenRing B) (f : Fin k → OpenRing B) :
    frameExteriorD (chartFrame B e) k (a • exteriorPower.ιMulti _ k (fun i => D ℚ _ (f i))) =
      exteriorPower.ιMulti _ (k+1) (Fin.cons (D ℚ _ a) (fun i => D ℚ _ (f i))) :=
  frameExteriorD_exact_generator _ (chartFrame_commute B e) a f

/-- The genuine relative exterior form represented by its ordered coefficients. -/
abbrev asForm (w : CoordinateForm d k (OpenRing B)) : ⋀[OpenRing B]^k Ω[OpenRing B⁄K] :=
  (formCoordinates (spatialFrame B e) k).symm w

/-- For an affine relative form, the coefficientwise connection in the
period construction agrees with the parameter action in the splitting. -/
theorem relative_parameterAction (w : FrameForms B e k) :
    parameterAction (parameterDerivative (polarPolynomial B)) (spatialFrame B e) (asForm B e w.val) =
      asForm B e (((frameDegreeConnection B e k).deriv w).val) := by
  apply (formCoordinates (spatialFrame B e) k).injective
  simp only [parameterAction, asForm, LinearEquiv.apply_symm_apply]
  rfl

theorem relative_exteriorD (w : FrameForms B e k) :
    frameExteriorD (spatialFrame B e) k (asForm B e w.val) = asForm B e ((frameD B e k w).val) := by
  apply (formCoordinates (spatialFrame B e) (k+1)).injective
  rw [frameExteriorD_coords]
  simp only [asForm, LinearEquiv.apply_symm_apply]
  funext s
  change (∑ i : Fin (k+1), (-1:ℤ)^i.val • frameDerivative (spatialFrame B e) (s i)
    (w.val (omitDirection s i))) = _
  simp only [spatialFrame_deriv]
  rfl

/-- In every exterior degree the connection on a closed relative period
form is the connecting class of the absolute-to-relative de Rham sequence:
d of the chosen absolute lift is dz wedged with the lifted connection. -/
theorem relative_cocycle_katzOda (w : FrameForms B e k) (hw : frameD B e k w = 0) :
    let P := parameterDerivative (polarPolynomial B)
    let hP := parameter_algebraMap (polarPolynomial B)
    frameExteriorD (chartFrame B e) k (liftForm P hP (spatialFrame B e) (asForm B e w.val)) =
      wedgeDz P hP k (asForm B e (((frameDegreeConnection B e k).deriv w).val)) := by
  dsimp only
  rw [← relative_parameterAction]
  apply katzOda_closed
  rw [relative_exteriorD, hw]
  exact (formCoordinates (spatialFrame B e) (k+1)).symm.map_zero

end
end BinomialPowerSums.AffineKatzOda
