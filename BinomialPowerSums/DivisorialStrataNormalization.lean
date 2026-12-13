import BinomialPowerSums.ClosedStratumGeneration
import BinomialPowerSums.ClosedStratumResidue
import BinomialPowerSums.DivisorialResidueSymbol

/-! # Normalization of residue in the global labels

Each symbol extracts the restriction of its ordinary part on the named
intersection, and has zero residue on every other intersection. This
includes intersections disjoint from the chosen open. -/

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

local notation "t" => chartFactor C.normal C.equation

omit [LinearOrder ι] in
private theorem active_restriction (T : Labels C.I w) (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    ClosedForms.unit p (C.intersection T.1) V q
      (pullForm (C.activeAlgebra T).toAlgHom q
        (exteriorPullback K (ambient p V) (FaceRing t (C.activeFace T).1.1) q η)) =
      fromAmbient p (C.intersection T.1) V q η := by
  have h := ClosedForms.affineIso_mk p (C.intersection T.1) ⟨V,C.affine⟩ (C.active_ideal T) q
  exact ConcreteCategory.congr_hom h η

private theorem orient_twice {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (ε : ℤˣ) (f : M →+ N) (x : M) : (ε : ℤ) • f (ε • x) = f x := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Units.smul_def]

private theorem visible_symbol (T : Labels C.I (w+1)) (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    C.strataResidue w q (C.symbol (Labels.map C.component T) η) =
      Pi.single (M := fun S : Labels ι (w+1) => sections p (stratumIdeal D S.1) V q)
        (Labels.map C.component T) (fromAmbient p (C.intersection T.1) V q η) := by
  rw [strataResidue,LinearEquiv.trans_apply,C.affineResidue_symbol,map_zsmul,C.faceSectionsEquiv_single]
  funext S
  rw [Pi.smul_apply]
  by_cases h : S = Labels.map C.component T
  · subst S
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact (orient_twice (C.orientation T)
      (ClosedForms.unit p (C.intersection T.1) V q).hom.toAddMonoidHom
      (pullForm (C.activeAlgebra T).toAlgHom q
        (exteriorPullback K (ambient p V) (FaceRing t (C.activeFace T).1.1) q η))).trans
        (C.active_restriction T η)
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,smul_zero]

/-- Poincaré normalization on the symbols, using the same component
order on all charts. -/
theorem strataResidue_symbol (T : Labels ι (w+1)) (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    C.strataResidue w q (C.symbol T η) =
      Pi.single (M := fun S : Labels ι (w+1) => sections p (stratumIdeal D S.1) V q)
        T (fromAmbient p (stratumIdeal D T.1) V q η) := by
  by_cases h : (T.1 : Set ι) ⊆ Set.range C.component
  · obtain ⟨L,rfl⟩ := (Labels.mem_range_map C.component T).mpr h
    exact C.visible_symbol L η
  · rw [C.symbol_single T h,map_zero,(C.missing_sections T h q).elim
      (fromAmbient p (stratumIdeal D T.1) V q η) 0, Pi.single_zero]

end
end BinomialPowerSums.DivisorialLog.ComponentChart
