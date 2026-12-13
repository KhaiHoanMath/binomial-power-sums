import BinomialPowerSums.DivisorialRingComplex
import BinomialPowerSums.DivisorialRegularForms
import BinomialPowerSums.DivisorialOpenImmersion

/-! # Regular forms in the ring model of each logarithmic lattice

Inside the open complement, the restriction from regular forms to every
weight of the logarithmic complex is an isomorphism. This works for an
arbitrary algebra presheaf, before choosing an absolute or relative base.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior
noncomputable section
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

section
variable {X : TopCat.{u}} (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{u} K) (U : Opens X)
    (b : Option ℕ)

/-- Restrict a regular form to its image in the logarithmic lattice. -/
def regular (n : ℕ) : formPresheaf R n ⟶ presheaf R U b n where
  app V := ModuleCat.ofHom <| ((formPresheaf R n).map (restrictionArrow U V)).hom.codRestrict _
    (fun x => by
      apply ringWeight_mono (rho R U V) n (Nat.zero_le _)
      rw [ringWeight_zero]
      exact ⟨x,rfl⟩)
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    let F := formPresheaf R n
    have h : F.map i ≫ F.map (restrictionArrow U W) =
        F.map (restrictionArrow U V) ≫ F.map ((meetFunctor U).map i) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl
    exact CategoryTheory.congr_fun h x

theorem regular_d (n : ℕ) :
    regular R U b n ≫ differential R U b n = presheafDifferential R n ≫ regular R U b (n+1) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact CategoryTheory.congr_fun ((presheafDifferential R n).naturality (restrictionArrow U V)) x

theorem regular_isIso_app {V : (Opens X)ᵒᵖ} (hV : V.unop ≤ U) (n : ℕ) :
    IsIso ((regular R U b n).app V) := by
  have he : (meetFunctor U).obj V = V := by
    apply unop_injective
    change U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V.unop) = V.unop
    rw [Opens.functor_map_eq_inf, inf_eq_left.mpr hV]
  have hi : IsIso (restrictionArrow U V) := by
    rw [Subsingleton.elim (restrictionArrow U V) (eqToHom he.symm)]
    infer_instance
  have hf := (ConcreteCategory.isIso_iff_bijective
    ((formPresheaf R n).map (restrictionArrow U V))).mp inferInstance
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    exact hf.injective (congrArg (fun z : term R U b n V => z.val) h)
  · intro y
    obtain ⟨x,hx⟩ := hf.surjective y.val
    exact ⟨x,Subtype.ext hx⟩

/-- Regular forms as a map into the sheafified ring model. -/
def regularHom : fromAlgebraPresheaf R ⟶ sheafComplex R U b :=
  CochainComplex.ofHom (fun n => GeneratedFormSheaf.sheafify.map (regular R U b n)) fun n => by
    rw [fromAlgebraPresheaf_d, sheafComplex_d, sheafDifferential, ← Functor.map_comp,
      ← Functor.map_comp, regular_d]

theorem regularHom_increase {b c : Option ℕ} (h : Below b c) :
    regularHom R U b ≫ sheafIncrease R U h = regularHom R U c := by
  apply HomologicalComplex.hom_ext
  intro n
  change GeneratedFormSheaf.sheafify.map (regular R U b n) ≫
      GeneratedFormSheaf.sheafify.map (step R U h n) =
    GeneratedFormSheaf.sheafify.map (regular R U c n)
  rw [← Functor.map_comp]
  rfl

end

section
variable {X Y : Scheme.{u}} (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{u} K)
    (j : Y ⟶ X) [IsOpenImmersion j] (b : Option ℕ)
private instance pullZero :
    (j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

abbrev pullComplex (K : Type u) [Field K] :=
  (j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).mapHomologicalComplex (.up ℕ)

/-- Regular forms become all logarithmic forms upon restriction to the complement. -/
theorem regularHom_open_isIso :
    IsIso ((pullComplex j K).map (regularHom R j.opensRange b)) := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let L := Opens.grothendieckTopology (TopCat.of X)
  let e := j.opensFunctor.pushforwardContinuousSheafificationCompatibility
    (ModuleCat.{u} K) J L
  suffices ∀ n : ℕ, IsIso (((pullComplex j K).map (regularHom R j.opensRange b)).f n) by
    exact HomologicalComplex.Hom.isIso_of_components _
  intro n
  let f := regular R j.opensRange b n
  have hi : IsIso (Functor.whiskerLeft j.opensFunctor.op f) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro V
    exact regular_isIso_app R j.opensRange b (j.image_le_opensRange V.unop) n
  change IsIso ((j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).map
    (GeneratedFormSheaf.sheafify.map f))
  exact (NatIso.isIso_map_iff e f).mp (inferInstanceAs (IsIso
    ((presheafToSheaf J (ModuleCat.{u} K)).map (Functor.whiskerLeft j.opensFunctor.op f))))

/-- The identification on an open subscheme, with the arrow from regular forms. -/
def regularOpenIso (p : X ⟶ Spec (.of K)) :
    sheafDeRhamComplex (j ≫ p) ≅ (pullComplex j K).obj
      (sheafComplex (SchemeForms.regularAlgebras p) j.opensRange b) :=
  have := regularHom_open_isIso (SchemeForms.regularAlgebras p) j b
  (deRhamOpenIso p j).symm ≪≫ asIso ((pullComplex j K).map
    (regularHom (SchemeForms.regularAlgebras p) j.opensRange b))

end
end
end BinomialPowerSums.DivisorialLog.RingComplex
