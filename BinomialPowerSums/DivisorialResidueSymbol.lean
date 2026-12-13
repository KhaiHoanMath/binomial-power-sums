import BinomialPowerSums.CartierCrossingNormalization
import BinomialPowerSums.DivisorialAffineResidue
import BinomialPowerSums.DivisorialFaceEquiv
import BinomialPowerSums.DivisorialSymbol

/-! # Affine Poincaré residue of a global symbol

The defining dlog factors of a symbol are in global order. The affine
calculation uses the order of coframe positions instead. Their comparison
is precisely the orientation character of the selected components. -/

namespace BinomialPowerSums.DivisorialLog.ComponentChart
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClosedForms
open KaehlerDifferential ProductLogResidue.SplitLaurent
open UniversalExterior CrossingResidue LogBoundary CartierCrossing
open scoped Classical ExteriorAlgebra
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u} [LinearOrder ι]
    {p : X ⟶ Spec (.of K)} {U V : Opens X} {D : ι → X.IdealSheafData}
    (C : ComponentChart p U V D) {w q : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

private instance punctureAlgebra (p : X ⟶ Spec (.of K)) (U V : Opens X) :
    Algebra (ambient p V) (puncture p U V) := (toPuncturedRing p U (op V)).toRingHom.toAlgebra

private instance punctureTower (p : X ⟶ Spec (.of K)) (U V : Opens X) :
    IsScalarTower K (ambient p V) (puncture p U V) :=
  IsScalarTower.of_algebraMap_eq fun c => ((toPuncturedRing p U (op V)).commutes c).symm

local notation "B" => logBasis (∏ i, C.equation i) C.normal C.toAdapted.coframe C.boundaryUnit
local notation "t" => chartFactor C.normal C.equation

private theorem factors_eq (T : Labels C.I (w+1)) :
    letI := C.toAdapted.puncture_localization
    C.normalFactors (Labels.map C.component T) = normalBlock B (C.activeFace T).1 ∘ C.reorder T := by
  let := C.toAdapted.puncture_localization
  funext i
  change dlog (K:=K) (C.unitAt ((C.visibleEquiv _ T).1.1.orderEmbOfFin _ i)) =
    B ((C.activeFace T).1.1.orderEmbOfFin _ (C.reorder T i))
  rw [← C.component_globalOrder,← C.normal_chartOrder,C.chartOrder_reorder,C.unitAt_component,
    logBasis_normal _ C.normal _ C.equation C.boundaryUnit C.toAdapted.boundaryUnit_eq
      C.toAdapted.coframe_normal]

/-- A global normal symbol yields a single nonzero coordinate, with
the sign for the change to coframe order. -/
theorem affineResidue_symbol (T : Labels C.I (w+1)) (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    C.toAdapted.affineResidue w q (C.symbol (Labels.map C.component T) η) =
      (C.orientation T : ℤ) • Pi.single (M:=C.coordinateForms q) (C.activeFace T)
        (exteriorPullback K (ambient p V) (FaceRing t (C.activeFace T).1.1) q η) := by
  let := C.toAdapted.puncture_localization
  let a := normalBlock B (C.activeFace T).1
  have ha := normalBlock_mem (∏ i, C.equation i) C.normal C.toAdapted.coframe C.equation
    C.boundaryUnit C.toAdapted.boundaryUnit_eq C.toAdapted.coframe_normal (C.activeFace T)
  have h := normalClass_congr C.boundaryUnit (a ∘ C.reorder T) (fun i => ha (C.reorder T i))
    _ (C.normalFactors_mem (Labels.map C.component T))
    (fun i => by rw [C.factors_eq]; simp [a]) q
  rw [C.symbol_apply, h, normalClass_perm, LinearMap.smul_apply]
  simp only [Adapted.affineResidue, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [map_zsmul]
  apply congrArg ((C.orientation T : ℤ) • ·)
  exact gradedFaceForms_normalClass (∏ i, C.equation i) C.normal C.toAdapted.coframe C.equation
    C.boundaryUnit C.toAdapted.boundaryUnit_eq C.toAdapted.coframe_normal C.toAdapted.puncture_injective
    w q (C.toAdapted.chart_transverse w q) (C.activeFace T) η

end
end BinomialPowerSums.DivisorialLog.ComponentChart
