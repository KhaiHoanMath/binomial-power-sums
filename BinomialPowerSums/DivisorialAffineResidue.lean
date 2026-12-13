import BinomialPowerSums.DivisorialResidueCoordinates
import BinomialPowerSums.DivisorialAffineGrade

/-! # Residue of the intrinsic presheaf on an adapted open

On an adapted affine open the actual quotient of the presheaf filtration
identifies with the product of the de Rham complexes of the intersections,
shifted by the pole weight. This includes the zero terms before the shift. -/

namespace BinomialPowerSums.DivisorialLog.Adapted
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open LogBoundary CrossingResidue UniversalExterior CartierCrossing
open scoped ExteriorAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable {p : X ⟶ Spec (.of K)} {U V : Opens X} (C : Adapted p U V)
private abbrev A (p : X ⟶ Spec (.of K)) (V : Opens X) := (SchemeForms.regularAlgebras p).obj (op V)
private abbrev S (p : X ⟶ Spec (.of K)) (U V : Opens X) :=
  (SchemeForms.regularAlgebras p).obj (puncturedOpen U (op V))
local notation "A₀" => A p V
local notation "S₀" => S p U V
local notation "ρ" => toPuncturedRing p U (op V)
local notation "t" => chartFactor C.normal C.equation
local notation "N" => components C.normal
private instance chartA : Algebra A₀ S₀ := (ρ).toRingHom.toAlgebra
private instance chartT : IsScalarTower K A₀ S₀ :=
  IsScalarTower.of_algebraMap_eq fun k => ((ρ).commutes k).symm

/-- The residue isomorphism on the presheaf quotient in exterior degree w+1+q. -/
def affineResidue (w q : ℕ) :
    gradeTerm p U w (w+1+q) (op V) ≃ₗ[K] faceForms K t N (w+1) q :=
  letI := C.puncture_localization
  (gradeEquiv p U V C.affine_cut C.boundaryUnit C.weight_eq w (w+1+q)).symm.trans
    (residueAt (∏ i, C.equation i) C.normal C.coframe C.equation C.boundaryUnit
      C.boundaryUnit_eq C.coframe_normal C.puncture_injective w q (C.chart_transverse w q))

theorem affineResidue_d (w q : ℕ) (x : gradeTerm p U w (w+1+q) (op V)) :
    C.affineResidue w (q+1) ((gradeDifferential p U w (w+1+q)).app (op V) x) =
      (-1:ℤ)^(w+1) • faceDifferential K t N (w+1) q (C.affineResidue w q x) := by
  have := C.puncture_localization
  obtain ⟨y,rfl⟩ := (gradeEquiv p U V C.affine_cut C.boundaryUnit C.weight_eq w (w+1+q)).surjective x
  rw [gradeEquiv_d]
  simp only [affineResidue, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  erw [(gradeEquiv p U V C.affine_cut C.boundaryUnit C.weight_eq w (w+1+(q+1))).symm_apply_apply]
  funext T
  exact gradedFaceForms_d (∏ i, C.equation i) C.normal C.coframe C.equation C.boundaryUnit
    C.boundaryUnit_eq C.coframe_normal C.coframe_commutes C.puncture_injective w q
    (C.chart_transverse w q) (C.chart_transverse w (q+1)) y T

/-- The affine comparison on the entire evaluated presheaf complex. -/
def affineResidueIso (w : ℕ) :
    (((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} K)).obj (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (gradeComplex p U w) ≅
        iteratedDelay (faceComplex K t N (w+1)) (w+1) :=
  (gradeComplexIso p U V C.affine_cut C.boundaryUnit C.weight_eq w).symm ≪≫ C.ringResidueIso w

end
end BinomialPowerSums.DivisorialLog.Adapted
