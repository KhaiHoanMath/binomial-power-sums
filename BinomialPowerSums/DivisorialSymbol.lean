import BinomialPowerSums.DivisorialAffineGrade
import BinomialPowerSums.DivisorialComponentTransition
import BinomialPowerSums.DivisorialFaceLabels
import BinomialPowerSums.CrossingNormalPullback

/-! # Normal symbols of globally labeled components

The normal factors are written in the global order. An omitted component
contributes the zero factor. When a chart is restricted, its normal factors
change only by regular differentials, which vanish modulo the lower weight.
-/

namespace BinomialPowerSums.DivisorialLog.ComponentChart
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite SchemeForms ClosedForms
open UniversalExterior CrossingResidue LogBoundary
open scoped Classical ExteriorAlgebra
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u} [LinearOrder ι]
    {p : X ⟶ Spec (.of K)} {U V W : Opens X} {D : ι → X.IdealSheafData}
    (C : ComponentChart p U V D) (C' : ComponentChart p U W D) {w q : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

private instance punctureAlgebra (p : X ⟶ Spec (.of K)) (U V : Opens X) :
    Algebra (ambient p V) (puncture p U V) := (toPuncturedRing p U (op V)).toRingHom.toAlgebra

private instance punctureTower (p : X ⟶ Spec (.of K)) (U V : Opens X) :
    IsScalarTower K (ambient p V) (puncture p U V) :=
  IsScalarTower.of_algebraMap_eq fun c => ((toPuncturedRing p U (op V)).commutes c).symm

/-- The logarithmic covectors of the chosen components, in the global order. -/
def normalFactors (T : Labels ι (w+1)) (i : Fin (w+1)) : Ω[puncture p U V⁄K] :=
  dlog (C.unitAt (T.1.orderEmbOfFin T.2 i))

theorem normalFactors_mem (T : Labels ι (w+1)) (i : Fin (w+1)) :
    C.normalFactors T i ∈ logOne (A := ambient p V) C.boundaryUnit := by
  unfold normalFactors
  by_cases h : T.1.orderEmbOfFin T.2 i ∈ Set.range C.component
  · obtain ⟨j, hj⟩ := h
    rw [← hj, C.unitAt_component]
    exact (show Submodule.span (ambient p V) (Set.range fun k =>
      dlog (K := K) (C.boundaryUnit k)) ≤ logOne (A := ambient p V) C.boundaryUnit
      from le_sup_right) (Submodule.subset_span ⟨j,rfl⟩)
  · rw [C.unitAt_absent h]
    simp [dlog]

/-- Wedge a regular form with the logarithmic covectors and take its class
in the presheaf quotient. -/
def symbol (T : Labels ι (w+1)) :
    (⋀[ambient p V]^q Ω[ambient p V⁄K]) →ₗ[K] gradeTerm p U w (w+1+q) (op V) :=
  (gradeEquiv p U V C.toAdapted.affine_cut C.boundaryUnit C.toAdapted.weight_eq w (w+1+q)).toLinearMap.comp
    (normalClassK C.boundaryUnit (C.normalFactors T) (C.normalFactors_mem T) q)

theorem symbol_apply (T : Labels ι (w+1)) (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    C.symbol T η =
      gradeEquiv p U V C.toAdapted.affine_cut C.boundaryUnit C.toAdapted.weight_eq w (w+1+q)
        (normalClass C.boundaryUnit (C.normalFactors T) (C.normalFactors_mem T) q η) := by
  simp only [symbol, LinearMap.comp_apply, LinearEquiv.coe_coe, normalClassK_apply]

/-- Symbols of a global intersection absent from the chart vanish. -/
theorem symbol_single (T : Labels ι (w+1)) (h : ¬ (T.1 : Set ι) ⊆ Set.range C.component)
    (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) : C.symbol T η = 0 := by
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp h
  obtain ⟨i, rfl⟩ := (show j ∈ Set.range (T.1.orderEmbOfFin T.2) by
    rw [Finset.range_orderEmbOfFin]
    exact hj)
  have hi : C.normalFactors T i = 0 := by
    rw [normalFactors, C.unitAt_absent hj']
    simp [dlog]
  unfold symbol
  rw [LinearMap.comp_apply, normalClassK_zero _ _ _ i hi, map_zero]

omit [LinearOrder ι] in
private theorem project_restrict (a : W ⟶ V) (n : ℕ)
    (x : weightSpace (K:=K) (A:=ambient p V) C.boundaryUnit n (w+1))
    (y : weightSpace (K:=K) (A:=ambient p W) C'.boundaryUnit n (w+1))
    (h : pullForm (punctureMap p U a) n x.1 = y.1) :
    (gradePresheaf p U w n).map a.op
      (gradeEquiv p U V C.toAdapted.affine_cut C.boundaryUnit C.toAdapted.weight_eq w n
        (gradeProjection (A:=ambient p V) C.boundaryUnit n w x)) =
    gradeEquiv p U W C'.toAdapted.affine_cut C'.boundaryUnit C'.toAdapted.weight_eq w n
      (gradeProjection (A:=ambient p W) C'.boundaryUnit n w y) := by
  rw [gradeEquiv_projection, gradeEquiv_projection]
  change projectGrade p U w n (op W) ((weightPresheaf p U (w+1) n).map a.op _) = _
  apply congrArg (projectGrade p U w n (op W))
  apply Subtype.ext
  change (onComplement p U n).map a.op
    (chartWeightEquiv p U V C.toAdapted.affine_cut C.boundaryUnit C.toAdapted.weight_eq (w+1) n x).1 =
    (chartWeightEquiv p U W C'.toAdapted.affine_cut C'.boundaryUnit C'.toAdapted.weight_eq (w+1) n y).1
  rw [chartWeightEquiv_val, chartWeightEquiv_val, ← h]
  let g := (Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor).op.map a.op
  exact congrArg (fun m : (formPresheaf (regularAlgebras p) n).obj (puncturedOpen U (op V)) ⟶ _ =>
    m x.1) ((toSheafify _ (formPresheaf (regularAlgebras p) n)).naturality g).symm

/-- A symbol with fixed global labels commutes with arbitrary chart
restriction, including a change in the list of active components. -/
theorem normalClass_restrict (a : W ⟶ V) (T : Labels ι (w+1))
    (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    (gradePresheaf p U w (w+1+q)).map a.op (C.symbol T η) =
      C'.symbol T (pullForm (ambientMap p a) q η) := by
  let b := pullOne (punctureMap p U a) ∘ C.normalFactors T
  have diff (i) : b i - C'.normalFactors T i ∈ regularOne (A:=ambient p W) (K:=K) :=
    C.dlog_restrict C' a (T.1.orderEmbOfFin T.2 i)
  have hb (i) : b i ∈ logOne (A:=ambient p W) C'.boundaryUnit := by
    have h := (show regularOne (A:=ambient p W) (K:=K) ≤
      logOne C'.boundaryUnit from le_sup_left) (diff i)
    simpa only [sub_add_cancel] using (logOne (A:=ambient p W) C'.boundaryUnit).add_mem h (C'.normalFactors_mem T i)
  rw [C.symbol_apply, C'.symbol_apply, ← normalClass_congr C'.boundaryUnit
    (C'.normalFactors T) (C'.normalFactors_mem T) b hb diff q]
  refine C.project_restrict C' a (w+1+q)
    ⟨_, normalWedge_mem C.boundaryUnit (C.normalFactors T) (C.normalFactors_mem T) η⟩
    ⟨_, normalWedge_mem C'.boundaryUnit b hb (pullForm (ambientMap p a) q η)⟩ ?_
  exact pull_normalWedge (ambientMap p a) (punctureMap p U a)
    (punctureMap_naturality p U a) (C.normalFactors T) η

end
end BinomialPowerSums.DivisorialLog.ComponentChart
