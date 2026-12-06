import BinomialPowerSums.DixonGlobalForms
import BinomialPowerSums.DixonProjectiveOverlap

/-! # The regular invariant differential on the smooth proper Dixon cubic -/
namespace BinomialPowerSums.DixonElliptic.ProjectiveModel
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open SchemeForms FullAffine OpenHypercohomology
noncomputable section
variable {k : Type} [Field k] (t : k) (ht : t≠0)
attribute [local instance] chart_open
set_option backward.isDefEq.respectTransparency false

private theorem agree_on_intersection {X : Scheme} (F : (Opens X)ᵒᵖ ⥤ ModuleCat k)
    {U V W : Opens X} (h : W=U⊓V) (a : F.obj (op U)) (b : F.obj (op V))
    (hw : F.map (homOfLE (h ▸ inf_le_left : W ≤ U)).op a =
      F.map (homOfLE (h ▸ inf_le_right : W ≤ V)).op b) :
    F.map (Opens.infLELeft U V).op a = F.map (Opens.infLERight U V).op b := by
  subst W
  exact hw

/-- On the scheme-theoretic intersection the two signed chart representatives
of the regular invariant form agree as actual presheaf sections. -/
theorem chartForm_agrees (hΔ : t^3*(1-27*t)≠0) (i j : Bool) :
    (omegaPresheaf (toBase t)).map (Opens.infLELeft (chartOpen t ht i) (chartOpen t ht j)).op (chartForm t ht hΔ i) =
      (omegaPresheaf (toBase t)).map (Opens.infLERight (chartOpen t ht i) (chartOpen t ht j)).op (chartForm t ht hΔ j) := by
  let f (s : Bool) := chartMap t s ht
  let d := firstMap t ≫ f true
  let W := d ''ᵁ ⊤
  let α := IsScalarTower.toAlgHom k (FullAffine.Ring t) (OverlapRing t)
  have hW : W = chartOpen t ht true ⊓ chartOpen t ht false := by
    simpa only [W,chartOpen,Scheme.Hom.image_top_eq_opensRange,d,f] using overlap_opensRange t ht
  have hd : d ≫ toBase t = Spec.map (CommRingCat.ofHom (algebraMap k (OverlapRing t))) := by
    change (firstMap t ≫ chartMap t true ht) ≫ _=_
    rw [Category.assoc,chart_over,firstMap,← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k (FullAffine.Ring t) (OverlapRing t)).symm
  let coord := chartCoordinates (toBase t) d hd
  let w := invariantForm t hΔ
  have hform : pullOne (second t) w = -pullOne α w := overlap_forms t hΔ
  have hT (m : W ⟶ chartOpen t ht true) :
      (omegaPresheaf (toBase t)).map m.op (chartForm t ht hΔ true) = pullOne coord (pullOne α w) := by
    change pullOne _ (pullOne (chartCoordinateMap t ht true) w) = _
    rw [← pullOne_comp,chartCoordinates_restrict (toBase t) α (f true) d _ hd rfl m,pullOne_comp]
  have hF (m : W ⟶ chartOpen t ht false) :
      (omegaPresheaf (toBase t)).map m.op (chartForm t ht hΔ false) = pullOne coord (pullOne α w) := by
    change pullOne _ (-pullOne (chartCoordinateMap t ht false) w) = _
    rw [map_neg,← pullOne_comp,chartCoordinates_restrict (toBase t) (second t) (f false) d _
      hd (overlap_square t ht).symm m,pullOne_comp,hform,map_neg,neg_neg]
  cases i <;> cases j
  · rfl
  · apply agree_on_intersection _ (hW.trans (inf_comm ..))
    exact (hF _).trans (hT _).symm
  · apply agree_on_intersection _ hW
    exact (hT _).trans (hF _).symm
  · rfl

/-- The global invariant form in the relative Kähler sheaf of the proper model. -/
def properInvariantForm (hΔ : t^3*(1-27*t)≠0) : (omegaSheaf (toBase t)).obj.obj (op ⊤) :=
  (existsUnique_globalInvariantForm t ht hΔ (chartForm_agrees t ht hΔ)).exists.choose

theorem properInvariantForm_restrict (hΔ : t^3*(1-27*t)≠0) (i : Bool) :
    (omegaSheaf (toBase t)).obj.map (homOfLE (show chartOpen t ht i ≤ ⊤ from le_top)).op
      (properInvariantForm t ht hΔ) = regularize (toBase t) (chartOpen t ht i) (chartForm t ht hΔ i) :=
  (existsUnique_globalInvariantForm t ht hΔ (chartForm_agrees t ht hΔ)).exists.choose_spec i

/-- The derived degree-one class of the invariant form on the proper curve. -/
def properInvariantClass (hΔ : t^3*(1-27*t)≠0) : group (boundedCurve (toBase t)) ⊤ 1 :=
  regularFormClass (toBase t) ⊤ (properInvariantForm t ht hΔ)

theorem properInvariantClass_restrict (hΔ : t^3*(1-27*t)≠0) (i : Bool) :
    restrict (boundedCurve (toBase t)) (homOfLE (show chartOpen t ht i ≤ ⊤ from le_top)) 1
      (properInvariantClass t ht hΔ) =
        regularFormClass (toBase t) _ (regularize (toBase t) _ (chartForm t ht hΔ i)) := by
  have h := regularFormClass_restrict (toBase t) (homOfLE (show chartOpen t ht i ≤ ⊤ from le_top))
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (properInvariantForm t ht hΔ)).trans
    (congrArg _ (properInvariantForm_restrict t ht hΔ i))

end
end BinomialPowerSums.DixonElliptic.ProjectiveModel
