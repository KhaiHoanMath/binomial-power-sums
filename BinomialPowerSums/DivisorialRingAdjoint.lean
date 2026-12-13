import BinomialPowerSums.DivisorialRingUnit
import BinomialPowerSums.DivisorialRingComparison
import BinomialPowerSums.DivisorialGlobalComparison

/-! # The adjoint restriction computes the direct image

The map adjoint to the restriction isomorphism agrees with the intrinsic
comparison with the direct image. We verify this first on regular forms.
This suffices since the restriction of the regular map to the open is
invertible and any map to a direct image is determined there.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior SchemeForms
noncomputable section
universe u
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (K : Type u) [Field K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

/-- To compare maps into the direct image it suffices to precompose
with a morphism that becomes invertible on the open. -/
theorem direct_ext {F G : CochainComplex (TopCat.Sheaf (ModuleCat.{u} K) X) ℕ}
    {H : CochainComplex (TopCat.Sheaf (ModuleCat.{u} K) Y) ℕ} (f : F ⟶ G)
    (hi : IsIso ((pullComplex j K).map f)) {a b : G ⟶ (directComplex j K).obj H}
    (h : f ≫ a = f ≫ b) : a = b := by
  apply HomologicalComplex.hom_ext
  intro n
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let W := (Opens.map j.base).op.obj V
  let Z := j.opensFunctor.op.obj W
  let i : V ⟶ Z := (homOfLE (j.image_preimage_le V.unop)).op
  have he : (Opens.map j.base).op.obj Z = W := congrArg op (j.preimage_image_eq W.unop)
  have hii : IsIso ((Opens.map j.base).op.map i) := by
    rw [Subsingleton.elim ((Opens.map j.base).op.map i) (eqToHom he.symm)]
    infer_instance
  have hm : Mono (((directComplex j K).obj H).X n |>.obj.map i) :=
    inferInstanceAs (Mono ((H.X n).obj.map ((Opens.map j.base).op.map i)))
  have hep : Epi ((f.f n).hom.app Z) :=
    inferInstanceAs (Epi ((((pullComplex j K).map f).f n).hom.app W))
  have hab : (a.f n).hom.app Z = (b.f n).hom.app Z := by
    apply (cancel_epi ((f.f n).hom.app Z)).mp
    exact congrArg (fun m : F ⟶ (directComplex j K).obj H => (m.f n).hom.app Z) h
  apply (cancel_mono ((((directComplex j K).obj H).X n).obj.map i)).mp
  rw [← (a.f n).hom.naturality i, ← (b.f n).hom.naturality i, hab]

variable (p : X ⟶ Spec (.of K))

private abbrev J (X : Scheme.{u}) := Opens.grothendieckTopology (TopCat.of X)
private abbrev P (n : ℕ) := formPresheaf (regularAlgebras p) n

private def restrictRange (U : Opens X) (n : ℕ) :
    (sheafDeRhamComplex p).X n ⟶ (puncturedComplex p U).X n where
  hom :=
    { app := fun V => (sheafify (J X) (P K p n)).map (restrictionArrow U V)
      naturality := fun V W i => by
        let F := sheafify (J X) (P K p n)
        change F.map i ≫ F.map (restrictionArrow U W) =
          F.map (restrictionArrow U V) ≫ F.map ((meetFunctor U).map i)
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl }

private theorem regular_to_range (U : Opens X)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V)) (n : ℕ) :
    ((regularWeightZeroIso p U h).hom ≫ toPunctured p U 0).f n = restrictRange K p U n := by
  let T := (puncturedComplex p U).X n
  let f : P K p n ⟶ T.obj := regularToZero p U n ≫ GeneratedFormSheaf.inclusion
    (onComplement p U) (onComplementD p U) (generators p U 0) n
  let S := presheafToSheaf (J X) (ModuleCat.{u} K)
  have hh : ((regularWeightZeroIso p U h).hom ≫ toPunctured p U 0).f n =
      S.map f ≫ (sheafificationAdjunction (J X) (ModuleCat.{u} K)).counit.app T := by
    rw [Functor.map_comp, Category.assoc]
    rfl
  rw [hh]
  apply CategoryTheory.Sheaf.hom_ext
  change sheafifyMap (J X) f ≫
    ((sheafificationAdjunction (J X) (ModuleCat.{u} K)).counit.app T).hom = _
  rw [sheafificationAdjunction_counit_app_val, sheafifyMap_sheafifyLift, Category.comp_id]
  apply sheafify_hom_ext (J X) _ _ T.property
  rw [toSheafify_sheafifyLift]
  apply NatTrans.ext
  funext V
  exact (toSheafify (J X) (P K p n)).naturality (restrictionArrow U V)

private theorem range_to_image (n : ℕ) :
    restrictRange K p j.opensRange n ≫ (puncturedComplexIso p j).hom.f n =
      (unit j K (sheafDeRhamComplex p) ≫ (directComplex j K).map (deRhamOpenIso p j).hom).f n := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let F := (sheafDeRhamComplex p).X n
  let W := (Opens.map j.base).op.obj V
  let i : (meetFunctor j.opensRange).obj V ⟶ j.opensFunctor.op.obj W := eqToHom (by
    apply congrArg op
    change j.opensRange.isOpenEmbedding.functor.obj
      ((Opens.map j.opensRange.inclusion').obj V.unop) = j ''ᵁ (j ⁻¹ᵁ V.unop)
    rw [Opens.functor_map_eq_inf, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm])
  let g := ((deRhamOpenIso p j).hom.f n).hom.app W
  change F.obj.map (restrictionArrow j.opensRange V) ≫ F.obj.map i ≫ g =
    F.obj.map (homOfLE (j.image_preimage_le V.unop)).op ≫ g
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

variable (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p j.opensRange V))

/-- The adjoint is the original logarithmic comparison, transported by the
two canonical isomorphisms of complexes. -/
theorem adjoint_eq_comparison :
    adjoint j K p none = (fullIso p j.opensRange h).hom ≫ fullToPunctured p j.opensRange ≫
      (puncturedComplexIso p j).hom := by
  let R := regularAlgebras p
  let U := j.opensRange
  apply direct_ext j K (regularHom R U none) (regularHom_open_isIso R j none)
  rw [regularHom_adjoint, ← regularHom_increase R U (below_full (some 0)), Category.assoc,
    ← Category.assoc (fullIso p j.opensRange h).hom, ← Category.assoc (sheafIncrease _ _ _),
    weightIso_punctured, Category.assoc _ (toPunctured _ _ _),
    ← Category.assoc (regularHom _ _ _), regularHom_weightIso, ← Category.assoc]
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, regular_to_range]
  exact (range_to_image j K p n).symm

include h in
/-- On an adapted cover in characteristic zero the adjoint of restriction
from the full lattice is a quasi-isomorphism. -/
theorem adjoint_quasiIso [CharZero K] : QuasiIso (adjoint j K p none) := by
  rw [adjoint_eq_comparison j K p h]
  have := fullToPunctured_quasiIso p j.opensRange h
  infer_instance

end
end BinomialPowerSums.DivisorialLog.RingComplex
