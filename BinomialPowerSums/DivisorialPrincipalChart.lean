import BinomialPowerSums.DivisorialAffineSquare
import BinomialPowerSums.DivisorialLogLocalTerms
import Mathlib.AlgebraicGeometry.AffineScheme

/-! # The restriction square for a principal puncture of an affine chart -/
namespace BinomialPowerSums.DivisorialLog
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (U : X.Opens)
variable (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (t : A)
private abbrev loc := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t)))
private abbrev punct := loc t ≫ j
private abbrev T := (puncturedOpen U (op j.opensRange)).unop
variable (h : j ⁻¹ᵁ U=PrimeSpectrum.basicOpen t)

include h in
theorem principal_chart_image : T U j = punct j t ''ᵁ ⊤ := by
  calc
    T U j = j.opensRange ⊓ U := Opens.functor_map_eq_inf _ _
    _ = j ''ᵁ (j ⁻¹ᵁ U) := (j.image_preimage_eq_opensRange_inf _).symm
    _ = j ''ᵁ (loc t).opensRange := congrArg (fun V : (Spec (.of A)).Opens => j ''ᵁ V)
      (h.trans (Scheme.Hom.opensRange_localizationAway (R:=.of A) t).symm)
    _ = (punct j t).opensRange := (Scheme.Hom.opensRange_comp _ _).symm
    _ = punct j t ''ᵁ ⊤ := (punct j t).image_top_eq_opensRange.symm

variable (hbase : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A)))

omit [IsOpenImmersion j] in
include hbase in
private theorem principal_over : punct j t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away t))) := by
  change (loc t ≫ j) ≫ p = _
  rw [Category.assoc,hbase]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1

set_option maxHeartbeats 1200000 in
include h hbase in
/-- The rings of the chart and its intersection with the open are the
actual localization square, including their structures over k. -/
def principalChartSquare : ChartSquare (IsScalarTower.toAlgHom k A (Localization.Away t))
    (toPuncturedRing p U (op j.opensRange)) := by
  let hle : T U j ≤ j.opensRange := (Opens.functor_map_eq_inf U j.opensRange).trans_le inf_le_left
  let φ := IsScalarTower.toAlgHom k A (Localization.Away t)
  have hc : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = punct j t := rfl
  exact chartSquare_of_images (A:=A) (S:=Localization.Away t) p φ j (punct j t) hbase
    (principal_over p j t hbase) hc j.opensRange (T U j) hle j.image_top_eq_opensRange.symm (principal_chart_image U j t h)

end
end BinomialPowerSums.DivisorialLog
