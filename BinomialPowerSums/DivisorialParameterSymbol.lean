import BinomialPowerSums.CrossingResidueParameter
import BinomialPowerSums.DivisorialSymbol
import BinomialPowerSums.DivisorialGradeParameter

/-! # The two Katz–Oda arrows on Poincaré symbols

Projection preserves the dlog factors and projects the ordinary part.
Insertion of dz acts by insertion on the ordinary part with a sign given
by the number of preceding dlog factors. -/

namespace BinomialPowerSums.DivisorialLog.ComponentChart
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClosedForms
open KaehlerDifferential ProductLogResidue.SplitLaurent
open UniversalExterior CrossingResidue LogBoundary CartierCrossing ParameterCotangent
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


section
variable (T : Labels ι (w+1)) (η : ⋀[ambient p V]^q Ω[ambient p V⁄K])

private def symbolRep : ringWeight (toPuncturedRing p U (op V)) (w+1+q) (w+1) :=
  ⟨normalWedge (C.normalFactors T) q η, by
    rw [C.toAdapted.weight_eq]
    exact normalWedge_mem _ _ (C.normalFactors_mem T) η⟩

private theorem symbol_eq_class :
    C.symbol T η = projectGrade p U w (w+1+q) (op V)
      (weightTermEquiv p U V C.toAdapted.affine_cut (w+1) (w+1+q) (C.symbolRep T η)) := by
  rw [C.symbol_apply]
  change projectGrade p U w (w+1+q) (op V)
      (chartWeightEquiv p U V C.toAdapted.affine_cut C.boundaryUnit C.toAdapted.weight_eq (w+1)
        (w+1+q) ⟨normalWedge (C.normalFactors T) q η,normalWedge_mem _ _ (C.normalFactors_mem T) η⟩) = _
  apply congrArg (projectGrade p U w (w+1+q) (op V))
  apply Subtype.ext
  rw [chartWeightEquiv_val,weightTermEquiv_val]
  rfl
end

end
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClosedForms
open KaehlerDifferential LogBoundary ParameterCotangent UniversalExterior CrossingResidue
open scoped ExteriorAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 550000

local notation "K" => RatFunc ℚ
variable {ι : Type} [LinearOrder ι] {X : Scheme.{0}} {U V : X.Opens}
  {D : ι → X.IdealSheafData} {w q : ℕ} {p : X ⟶ Spec (.of K)}
variable (C : ComponentChart p U V D) (E : ComponentChart (absoluteStructure p ℚ) U V D)
  (hu : ∀ j, E.unitAt j = C.unitAt j) (T : Labels ι (w+1))

private instance (priority := 1200) lowerAmbient : Algebra ℚ (ambient p V) :=
  inferInstanceAs (Algebra ℚ (ambient (absoluteStructure p ℚ) V))
private instance (priority := 1200) lowerPuncture : Algebra ℚ (puncture p U V) :=
  inferInstanceAs (Algebra ℚ (puncture (absoluteStructure p ℚ) U V))
private theorem towerRat (A : Type) [CommRing A] [Algebra ℚ A] [Algebra K A] :
    IsScalarTower ℚ K A := by
  constructor
  intro q r a
  rw [RatFunc.smul_eq_C_mul]
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  have h : (algebraMap K A).comp RatFunc.C = algebraMap ℚ A := Subsingleton.elim _ _
  rw [show algebraMap K A (RatFunc.C q) = algebraMap ℚ A q from RingHom.congr_fun h q]

private instance towerAmbient : IsScalarTower ℚ K (ambient p V) :=
  towerRat _
private instance towerPuncture : IsScalarTower ℚ K (puncture p U V) :=
  towerRat _

private instance absoluteTower : IsScalarTower ℚ (ambient p V) (puncture p U V) :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

private abbrev ambientProject (p : X ⟶ Spec (.of K)) (V : X.Opens) (q : ℕ) :
    (⋀[ambient (absoluteStructure p ℚ) V]^q Ω[ambient (absoluteStructure p ℚ) V⁄ℚ]) →
    (⋀[ambient p V]^q Ω[ambient p V⁄K]) :=
  ParameterCotangent.projection (S:=ambient p V) q

private abbrev ambientInsert (p : X ⟶ Spec (.of K)) (V : X.Opens) (q : ℕ) :
    (⋀[ambient p V]^q Ω[ambient p V⁄K]) →
    (⋀[ambient (absoluteStructure p ℚ) V]^(q+1) Ω[ambient (absoluteStructure p ℚ) V⁄ℚ]) :=
  canonicalWedgeDz (A:=ambient p V) q

include hu
private theorem project_normalFactors :
    map ℚ K (puncture p U V) (puncture p U V) ∘ E.normalFactors T = C.normalFactors T := by
  funext i
  change map ℚ K (puncture p U V) (puncture p U V)
    (dlog («K»:=ℚ) (S:=puncture p U V) (E.unitAt (T.1.orderEmbOfFin T.2 i))) = _
  rw [hu, dlog, map_smul, map_D, Algebra.algebraMap_self_apply]
  rfl

/-- Projection commutes with the normal symbol. -/
theorem gradeProject_symbol (η : ⋀[ambient (absoluteStructure p ℚ) V]^q Ω[ambient (absoluteStructure p ℚ) V⁄ℚ]) :
    gradeProject p U V C.toAdapted.affine_cut w (w+1+q) (E.symbol T η) =
      C.symbol T (ambientProject p V q η) := by
  rw [E.symbol_eq_class,C.symbol_eq_class,gradeProject_apply]
  apply congrArg (projectGrade p U w (w+1+q) (op V))
  apply congrArg (weightTermEquiv p U V C.toAdapted.affine_cut (w+1) (w+1+q))
  apply Subtype.ext
  have h := projection_normalWedge (A:=ambient p V) (S:=puncture p U V)
    (E.normalFactors T) (q:=q) η
  rw [C.project_normalFactors E hu T] at h
  exact h

/-- Insertion of dz on the graded quotient moves past all logarithmic factors. -/
theorem gradeInsert_symbol (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    gradeInsert p U V C.toAdapted.affine_cut w (w+1+q) (C.symbol T η) =
      (-1:ℤ)^(w+1) • E.symbol (q:=q+1) T (ambientInsert p V q η) := by
  rw [C.symbol_eq_class,E.symbol_eq_class,gradeInsert_apply]
  let L := (projectGrade (absoluteStructure p ℚ) U w (w+1+(q+1)) (op V)).comp
    (weightTermEquiv (absoluteStructure p ℚ) U V C.toAdapted.affine_cut (w+1) (w+1+(q+1))).toLinearMap
  refine Eq.trans ?_ (map_zsmul L ((-1:ℤ)^(w+1)) (E.symbolRep T (ambientInsert p V q η)))
  apply congrArg L
  apply Subtype.ext
  have h := canonicalWedgeDz_normalWedge (A:=ambient p V) (S:=puncture p U V)
    (E.normalFactors T) (q:=q) η
  rw [C.project_normalFactors E hu T] at h
  exact h

end
end BinomialPowerSums.DivisorialLog.ComponentChart
