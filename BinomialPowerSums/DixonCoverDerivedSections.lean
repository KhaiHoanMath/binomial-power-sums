import BinomialPowerSums.AffineCurveOpenCharts
import BinomialPowerSums.TwoOpenAffineChartComparison
import BinomialPowerSums.DixonCotangentFrame
import BinomialPowerSums.DixonProperOneForm

/-! # The canonical derived Čech comparison on the two affine Dixon charts -/
namespace BinomialPowerSums.DixonElliptic.ProjectiveModel
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open SchemeForms UniversalExterior OpenHypercohomology AffineCurveForms FullAffine
noncomputable section
attribute [local instance] chart_open HasDerivedCategory.standard
variable {k : Type} [Field k] (t : k) (ht : t ≠ 0) (hΔ : t^3*(1-27*t)≠0)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Each actual chart computes its derived sections by ordinary sections. -/
theorem chartSections_isIso (s : Bool) :
    IsIso (sectionLocalizationComparison (boundedCurve (toBase t)) (chartOpen t ht s)) := by
  let f := chartMap t s ht
  exact isIso_sectionLocalization_on_affine_chart f.base f.isOpenEmbedding (curveComplex (toBase t))
    (curveTerms_acyclic (toBase t) f (chart_over t s ht) (invariantFrame t hΔ))

/-- The same comparison holds on the scheme-theoretic intersection. -/
theorem overlapSections_isIso :
    IsIso (sectionLocalizationComparison (boundedCurve (toBase t)) (chartOpen t ht true ⊓ chartOpen t ht false)) := by
  let d := firstMap t ≫ chartMap t true ht
  have hd : d ≫ toBase t = affineStructure k (OverlapRing t) := by
    change (_ ≫ chartMap t true ht) ≫ _=_
    rw [Category.assoc,chart_over,firstMap,← Spec.map_comp]
    congr 1
  let b := localizedInvariantBasis t hΔ (Submonoid.powers (y t)) (OverlapRing t)
  let e := b.equiv (Module.Basis.singleton (Fin 1) (OverlapRing t)) (Equiv.refl _)
  have h := isIso_sectionLocalization_on_affine_chart d.base d.isOpenEmbedding (curveComplex (toBase t))
    (curveTerms_acyclic (toBase t) d hd e)
  have image : d ''ᵁ ⊤ = chartOpen t ht true ⊓ chartOpen t ht false := by
    simp only [chartOpen,Scheme.Hom.image_top_eq_opensRange]
    exact overlap_opensRange t ht
  change IsIso (sectionLocalizationComparison (boundedCurve (toBase t)) (d ''ᵁ ⊤)) at h
  rwa [image] at h

theorem chartOpen_sup : chartOpen t ht true ⊔ chartOpen t ht false = ⊤ := by
  have h := (cover t ht).iSup_opensRange
  change (⨆ i : Bool, (chartMap t i ht).opensRange)=⊤ at h
  simp only [chartOpen,Scheme.Hom.image_top_eq_opensRange]
  rw [← h]
  apply le_antisymm
  · exact sup_le (le_iSup _ true) (le_iSup _ false)
  · exact iSup_le fun i => by cases i <;> simp

/-- The Čech complex of ordinary sections on the two charts and their true
intersection computes the derived global sections on the proper curve. -/
theorem properCech_derived :
    Nonempty (DerivedCategory.Q.obj (twoOpenCechComplex (boundedCurve (toBase t))
      (chartOpen t ht true) (chartOpen t ht false)) ≅ derivedSections (boundedCurve (toBase t)) ⊤) := by
  have h := nonempty_twoOpenCechIso (boundedCurve (toBase t)) (chartOpen t ht true) (chartOpen t ht false)
    (chartSections_isIso t ht hΔ true) (chartSections_isIso t ht hΔ false) (overlapSections_isIso t ht hΔ)
  rwa [chartOpen_sup] at h

end
end BinomialPowerSums.DixonElliptic.ProjectiveModel
