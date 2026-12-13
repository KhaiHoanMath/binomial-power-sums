import BinomialPowerSums.MiddleDescentZero
import BinomialPowerSums.MiddleDescentOpen

/-! # Detection on an open cover

The restriction map on hypercohomology of degree zero is jointly
injective on every open cover. This is sheaf separatedness applied
to global representatives, after cancelling the two comparison
isomorphisms on the open.
-/

namespace BinomialPowerSums.MiddleDescent
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient VectorSheafScalars
open DivisorialLog.RingComplex DerivedOpenDirectImage
open TopologicalSpace Opposite
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

private theorem cancel_image {M N : ModuleCat.{0} K} (g : M ⟶ N) [IsIso g]
    {x : M} (h : g x = 0) : x = 0 :=
  (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective g).mp inferInstance)).mp h

variable {X Y : Scheme.{0}} (p : X ⟶ Spec (.of K)) (j : Y ⟶ X) [IsOpenImmersion j]

private abbrev A := sheafDeRhamComplex p

private theorem unit_zero (x : (hyperFunctor K (TopCat.of X) 0).obj (A p))
    (h : restriction j p 0 x = 0) :
    (hyperFunctor K (TopCat.of X) 0).map (unit j K (A p)) x = 0 := by
  let H := hyperFunctor K (TopCat.of X) 0
  let c := VectorSheafImage.hyperComparison K j.base 0
  have hc : IsIso (c.app (sheafDeRhamComplex (j ≫ p))) :=
    hyperComparison_zero j.base (sheafDeRhamComplex (j ≫ p))
  have he : H.map (restrictionComplex j p) x = 0 :=
    cancel_image (c.app (sheafDeRhamComplex (j ≫ p))) h
  rw [restrictionComplex, H.map_comp] at he
  exact cancel_image (H.map ((directComplex j K).map (deRhamOpenIso p j).hom)) he

private theorem value_zero (x : (hyperFunctor K (TopCat.of X) 0).obj (A p))
    (h : restriction j p 0 x = 0) :
    ((A p).X 0).obj.map (homOfLE (j.image_preimage_le ⊤)).op (value (A p) x) = 0 := by
  have he := ConcreteCategory.congr_hom (value_natural (unit j K (A p))) x
  exact he.symm.trans ((congrArg (value _) (unit_zero p j x h)).trans (map_zero _))

/-- A degree-zero class vanishing on all members of an open cover vanishes. -/
theorem jointly_injective {ι : Type} {U : ι → Scheme.{0}} (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] (hc : ⨆ i, (f i).opensRange = ⊤)
    (x : DivisorialLog.hypercohomology (sheafDeRhamComplex p) 0)
    (h : ∀ i, restriction (f i) p 0 x = 0) : x = 0 := by
  apply value_injective (A p)
  rw [map_zero]
  let W (i : ι) := (f i) ''ᵁ ((f i) ⁻¹ᵁ (⊤ : X.Opens))
  have hW : ⊤ ≤ iSup W := by
    simp only [W, Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange, hc, le_refl]
  apply TopCat.Sheaf.eq_of_locally_eq' ((A p).X 0) W ⊤
    (fun i => homOfLE ((f i).image_preimage_le ⊤)) hW
  intro i
  rw [map_zero]
  exact value_zero p (f i) x (h i)

end
end BinomialPowerSums.MiddleDescent
