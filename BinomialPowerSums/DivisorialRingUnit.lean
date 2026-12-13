import BinomialPowerSums.DivisorialRingOpen

/-! # The unit for restriction to an open immersion

The map on sections sends a form on V to its restriction to the image
of the inverse image of V. It is natural in the entire sheaf complex.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior DerivedOpenDirectImage
noncomputable section
universe u
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (K : Type u) [Field K]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

abbrev directComplex := (direct K j.base).mapHomologicalComplex (.up ℕ)

/-- The unit on a single sheaf, described by its components on opens. -/
def unitSheaf (F : TopCat.Sheaf (ModuleCat.{u} K) X) :
    F ⟶ (direct K j.base).obj ((j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).obj F) where
  hom :=
    { app := fun V => F.obj.map (homOfLE (j.image_preimage_le V.unop)).op
      naturality := fun V W i => by
        change F.obj.map i ≫ F.obj.map _ = F.obj.map _ ≫
          F.obj.map (j.opensFunctor.op.map ((Opens.map j.base).op.map i))
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl }

theorem unitSheaf_naturality {F G : TopCat.Sheaf (ModuleCat.{u} K) X} (f : F ⟶ G) :
    unitSheaf j K F ≫ (direct K j.base).map
      ((j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).map f) =
    f ≫ unitSheaf j K G := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  exact f.hom.naturality (homOfLE (j.image_preimage_le V.unop)).op

/-- The unit on arbitrary cochain complexes of vector sheaves. -/
def unit (F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} K) X) ℕ) :
    F ⟶ (directComplex j K).obj ((pullComplex j K).obj F) where
  f n := unitSheaf j K (F.X n)
  comm' i k _ := unitSheaf_naturality j K (F.d i k)

theorem unit_naturality {F G : CochainComplex (TopCat.Sheaf (ModuleCat.{u} K) X) ℕ}
    (f : F ⟶ G) :
    unit j K F ≫ (directComplex j K).map ((pullComplex j K).map f) =
    f ≫ unit j K G := by
  apply HomologicalComplex.hom_ext
  intro n
  exact unitSheaf_naturality j K (f.f n)

variable (p : X ⟶ Spec (.of K)) (b : Option ℕ)

/-- The adjoint to the identification of the lattice with regular forms on Y. -/
def adjoint :
    sheafComplex (SchemeForms.regularAlgebras p) j.opensRange b ⟶
      (directComplex j K).obj (sheafDeRhamComplex (j ≫ p)) :=
  unit j K _ ≫ (directComplex j K).map (regularOpenIso j b p).inv

/-- Postcomposition with the adjoint recovers ordinary restriction on regular forms. -/
theorem regularHom_adjoint :
    regularHom (SchemeForms.regularAlgebras p) j.opensRange b ≫ adjoint j K p b =
      unit j K (sheafDeRhamComplex p) ≫ (directComplex j K).map (deRhamOpenIso p j).hom := by
  let f := regularHom (SchemeForms.regularAlgebras p) j.opensRange b
  have hi := regularHom_open_isIso (SchemeForms.regularAlgebras p) j b
  have he : (pullComplex j K).map f ≫ (regularOpenIso j b p).inv = (deRhamOpenIso p j).hom := by
    change (asIso ((pullComplex j K).map f)).hom ≫
      (asIso ((pullComplex j K).map f)).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  unfold adjoint
  rw [← Category.assoc, ← unit_naturality, Category.assoc, ← Functor.map_comp, he]

end
end BinomialPowerSums.DivisorialLog.RingComplex
