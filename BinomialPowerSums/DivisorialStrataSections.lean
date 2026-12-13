import BinomialPowerSums.DivisorialFaceEquiv
import BinomialPowerSums.ClosedStratumProducts

/-! # From the chart computation to the actual residue sheaf

An affine chart has affine inverse image on each closed stratum.
Sheafification on those opens gives an isomorphism to the sections
of the product of the direct images, compatible with restriction.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite KaehlerDifferential
  CartierCrossing CrossingResidue ClosedForms UniversalExterior
open scoped Classical ExteriorAlgebra
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

variable (p : X ⟶ Spec (.of K)) (D : ι → X.IdealSheafData) (w : ℕ)
  {V W : Opens X}

/-- Restriction to a smaller open by the morphisms on the stratum algebras. -/
def strataFormsRestrict (a : W ⟶ V) (q : ℕ) :
    strataForms p D w V q →ₗ[K] strataForms p D w W q :=
  LinearMap.pi fun S => (pullForm (stratumMap p (stratumIdeal D S.1) a) q).comp (LinearMap.proj S)

/-- Pointwise sheafification of the finite family of closed stratum forms. -/
def strataFormsEquiv (hV : IsAffineOpen V) (q : ℕ) :
    strataForms p D w V q ≃ₗ[K] strataSections p D w V q := by
  have h (S : Labels ι w) : IsIso (ClosedForms.unit p (stratumIdeal D S.1) V q) :=
    isIso_toSheafify_exterior_affine _ (hV.preimage _) q
  exact LinearEquiv.piCongrRight (fun S : Labels ι w =>
    (asIso (ClosedForms.unit p (stratumIdeal D S.1) V q)).toLinearEquiv)

@[simp] theorem strataFormsEquiv_apply (hV : IsAffineOpen V) (q : ℕ)
    (x : strataForms p D w V q) (S : Labels ι w) :
    strataFormsEquiv p D w hV q x S = ClosedForms.unit p (stratumIdeal D S.1) V q (x S) := rfl

theorem strataFormsEquiv_d (hV : IsAffineOpen V) (q : ℕ) (x : strataForms p D w V q) :
    strataFormsEquiv p D w hV (q+1) (strataFormsD p D w V q x) =
      strataD p D w V q (strataFormsEquiv p D w hV q x) := by
  funext S
  rw [strataD_apply, strataFormsEquiv_apply, strataFormsEquiv_apply]
  exact ConcreteCategory.congr_hom (ClosedForms.unit_d p (stratumIdeal D S.1) V q).symm (x S)

theorem strataFormsEquiv_restrict (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (a : W ⟶ V) (q : ℕ) (x : strataForms p D w V q) :
    strataFormsEquiv p D w hW q (strataFormsRestrict p D w a q x) =
      strataRestrict p D w a q (strataFormsEquiv p D w hV q x) := by
  funext S
  rw [strataRestrict_apply, strataFormsEquiv_apply, strataFormsEquiv_apply]
  exact ConcreteCategory.congr_hom (ClosedForms.unit_naturality p (stratumIdeal D S.1) a q).symm (x S)

namespace ComponentChart
variable {p D w} {U : Opens X} (C : ComponentChart p U V D) [LinearOrder ι]
local notation "t" => chartFactor C.normal C.equation
local notation "N" => components C.normal

/-- Signed and labeled residue target on actual sections. -/
def faceSectionsEquiv (w q : ℕ) :
    faceForms K t N w q ≃ₗ[K] strataSections p D w V q :=
  (C.faceEquiv w q).trans (strataFormsEquiv p D w C.affine q)

theorem faceSectionsEquiv_apply (T : Labels C.I w) {q : ℕ} (x : faceForms K t N w q) :
    C.faceSectionsEquiv w q x (Labels.map C.component T) =
      ClosedForms.unit p (C.intersection T.1) V q
        (C.orientation T • pullForm (C.activeAlgebra T).toAlgHom q (x (C.activeFace T))) := by
  exact congrArg (fun z => ClosedForms.unit p (C.intersection T.1) V q z)
    (C.faceEquiv_apply T x)

theorem faceSectionsEquiv_d (w q : ℕ) (x : faceForms K t N w q) :
    C.faceSectionsEquiv w (q+1) (faceDifferential K t N w q x) =
      strataD p D w V q (C.faceSectionsEquiv w q x) := by
  exact (congrArg (strataFormsEquiv p D w C.affine (q+1)) (C.faceEquiv_d w q x)).trans
    (strataFormsEquiv_d p D w C.affine q (C.faceEquiv w q x))

end ComponentChart
end
end BinomialPowerSums.DivisorialLog
