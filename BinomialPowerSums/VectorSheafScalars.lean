import BinomialPowerSums.DeRhamProjectionOnSchemes
import BinomialPowerSums.DerivedOpenDirectImage
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Topology.Sheaves.LocallySurjective

/-! # Restriction of scalars on vector sheaves

For a field extension k → K, restriction of scalars is exact on sheaves
of vector spaces. Its left adjoint is sheafified extension of scalars.
The latter preserves monomorphisms since inclusions of vector spaces
split on each open. Consequently restriction takes injective sheaves
to injective sheaves.
-/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
universe u
variable (k K : Type u) [Field k] [Field K] [Algebra k K] (T : TopCat.{u})
set_option backward.isDefEq.respectTransparency false
local notation "J" => Opens.grothendieckTopology T

/-- Extension of scalars on sheaves is obtained by sheafifying the
objectwise extension of scalars. -/
abbrev extendVectorSheaves :=
  CategoryTheory.Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{u,u,u} (algebraMap k K))

/-- The extension-restriction adjunction on sheaves of vector spaces. -/
def vectorSheafAdjunction : extendVectorSheaves k K T ⊣ restrictVectorSheaves.{u,u} k K T := by
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap k K)
  let ext := (adj.whiskerRight (Opens T)ᵒᵖ).comp (sheafificationAdjunction J (ModuleCat.{u} K))
  exact ext.restrictFullyFaithful (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} k))
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

private theorem map_mono_of_field {M N : ModuleCat.{u} k} (f : M ⟶ N) (hf : Mono f) :
    Mono ((ModuleCat.extendScalars.{u,u,u} (algebraMap k K)).map f) := by
  obtain ⟨g,hg⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    ((ModuleCat.mono_iff_injective f).mp hf))
  have h : f ≫ ModuleCat.ofHom g = 𝟙 M := ModuleCat.hom_ext hg
  let E := ModuleCat.extendScalars.{u,u,u} (algebraMap k K)
  exact mono_of_mono_fac (show E.map f ≫ E.map (ModuleCat.ofHom g) = 𝟙 _ by
    rw [← Functor.map_comp, h, E.map_id])

/-- Extension of scalars preserves monomorphisms even though the chosen
linear retractions on individual opens need not commute with restriction. -/
instance extendVectorSheaves_preservesMonomorphisms :
    (extendVectorSheaves k K T).PreservesMonomorphisms where
  preserves f hf := by
    let E := ModuleCat.extendScalars.{u,u,u} (algebraMap k K)
    have hm : Mono (Functor.whiskerRight f.hom E) := by
      apply (NatTrans.mono_iff_mono_app _).mpr
      intro V
      exact map_mono_of_field k K (f.hom.app V)
        ((NatTrans.mono_iff_mono_app _).mp ((Sheaf.Hom.mono_iff_presheaf_mono _ _ f).mp hf) V)
    exact inferInstanceAs (Mono ((presheafToSheaf J (ModuleCat.{u} K)).map
      (Functor.whiskerRight f.hom E)))

/-- Scalar restriction preserves injective vector sheaves. -/
instance restrictVectorSheaves_preservesInjectiveObjects :
    (restrictVectorSheaves.{u,u} k K T).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (vectorSheafAdjunction k K T)

/-- The local lifts for a sheaf epimorphism are unchanged by restricting
the scalar field. -/
instance restrictVectorSheaves_preservesEpimorphisms :
    (restrictVectorSheaves.{u,u} k K T).PreservesEpimorphisms where
  preserves f hf := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi (X := T) ((restrictVectorSheaves.{u,u} k K T).map f)).mp
    have h := (TopCat.Sheaf.isLocallySurjective_iff_epi (X := T) f).mpr hf
    exact ⟨fun t => h.imageSieve_mem t⟩

/-- Scalar restriction is exact. -/
instance restrictVectorSheaves_preservesHomology :
    (restrictVectorSheaves.{u,u} k K T).PreservesHomology := by
  have := (vectorSheafAdjunction k K T).isRightAdjoint
  exact Functor.preservesHomology_of_preservesEpis_and_kernels (restrictVectorSheaves.{u,u} k K T)

end
end BinomialPowerSums.UniversalExterior
