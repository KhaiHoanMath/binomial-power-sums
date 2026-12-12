import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! # Natural comparisons by bounded-below injective resolutions

Suppose two functors on bounded-below complexes invert quasi-isomorphisms
and both receive a map from the same functor of complexes. If both maps
are isomorphisms on complexes of injectives, they determine a natural
isomorphism. Naturality uses the lifting property of K-injectives.
-/

namespace BinomialPowerSums.InjectiveComparison
open CategoryTheory
noncomputable section
variable {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C] [Category* D]
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private abbrev inj (C : Type*) [Category* C] [Abelian C] :=
  (InjectiveObject.ι C).mapCochainComplexPlus

private theorem resolution (X : CochainComplex.Plus C) :
    ∃ (I : CochainComplex.Plus (InjectiveObject C)) (i : X ⟶ (inj C).obj I),
      CochainComplex.Plus.quasiIso C i := by
  obtain ⟨n, hn⟩ := X.property
  obtain ⟨I, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective X n
  exact ⟨I, i, hi⟩

private abbrev htpy (C : Type*) [Category* C] [Abelian C] :=
  (HomologicalComplex.homotopyEquivalences C (.up ℤ)).inverseImage (CochainComplex.Plus.ι C)

omit [EnoughInjectives C] in
private theorem resolve_map {X Y : CochainComplex.Plus C}
    (I J : CochainComplex.Plus (InjectiveObject C)) (i : X ⟶ (inj C).obj I)
    (hi : CochainComplex.Plus.quasiIso C i) (j : Y ⟶ (inj C).obj J) (f : X ⟶ Y) :
    ∃ g : (inj C).obj I ⟶ (inj C).obj J, AreEqualizedByLocalization (htpy C) (f ≫ j) (i ≫ g) := by
  let Q := HomotopyCategory.Plus.quotient C
  let L := DerivedCategory.Plus.Qh (C := C)
  have : IsIso (L.map (Q.map i)) := by
    apply Localization.inverts L (HomotopyCategory.Plus.quasiIso C)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  have hJ : CochainComplex.IsKInjective ((Q.obj ((inj C).obj J)).obj.as) :=
    inferInstanceAs (CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj J.obj))
  obtain ⟨φ,hφ⟩ := (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
    (Q.obj ((inj C).obj I)) _ hJ).surjective (inv (L.map (Q.map i)) ≫ L.map (Q.map (f ≫ j)))
  obtain ⟨g, rfl⟩ := Q.map_surjective φ
  refine ⟨g, (areEqualizedByLocalization_iff Q (htpy C) _ _).mpr ?_⟩
  apply (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ hJ).injective
  change L.map (Q.map (f ≫ j)) = L.map (Q.map (i ≫ g))
  rw [Q.map_comp i g, L.map_comp, hφ, IsIso.hom_inv_id_assoc]

variable {O F G : CochainComplex.Plus C ⥤ D} (α : O ⟶ F) (β : O ⟶ G)
  (hF : (CochainComplex.Plus.quasiIso C).IsInvertedBy F)
  (hG : (CochainComplex.Plus.quasiIso C).IsInvertedBy G)
  (hα : ∀ I, IsIso (α.app ((inj C).obj I))) (hβ : ∀ I, IsIso (β.app ((inj C).obj I)))

private abbrev I (X : CochainComplex.Plus C) := (resolution X).choose
private abbrev i (X : CochainComplex.Plus C) := (resolution X).choose_spec.choose
private theorem hi (X : CochainComplex.Plus C) : CochainComplex.Plus.quasiIso C (i X) :=
  (resolution X).choose_spec.choose_spec

omit [EnoughInjectives C] in
include hα hβ in
private def cmp (A : CochainComplex.Plus (InjectiveObject C)) :
    F.obj ((inj C).obj A) ≅ G.obj ((inj C).obj A) :=
  (asIso (α.app ((inj C).obj A))).symm ≪≫ asIso (β.app ((inj C).obj A))

omit [EnoughInjectives C] in
private theorem cmp_natural {A B : CochainComplex.Plus (InjectiveObject C)}
    (g : (inj C).obj A ⟶ (inj C).obj B) :
    F.map g ≫ (cmp α β hα hβ B).hom = (cmp α β hα hβ A).hom ≫ G.map g := by
  apply (cancel_epi (α.app ((inj C).obj A))).mp
  simp only [cmp, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, ← α.naturality_assoc,
    IsIso.hom_inv_id_assoc, β.naturality, Category.assoc]

include hF hG hα hβ in
private def component (X : CochainComplex.Plus C) : F.obj X ≅ G.obj X := by
  have := hF (i X) (hi X)
  have := hG (i X) (hi X)
  exact asIso (F.map (i X)) ≪≫ cmp α β hα hβ (I X) ≪≫ (asIso (G.map (i X))).symm

omit [EnoughInjectives C] in
private theorem factors {X Y : CochainComplex.Plus C} {a b : X ⟶ Y}
    (h : AreEqualizedByLocalization (htpy C) a b)
    (hf : (CochainComplex.Plus.quasiIso C).IsInvertedBy F) :
    F.map a = F.map b :=
  h.map_eq_of_isInvertedBy F fun _ _ f h => hf f
    (homotopyEquivalences_le_quasiIso _ _ f.hom h)

include hF hG hα hβ in
/-- The functors agree naturally on all complexes. -/
def iso : F ≅ G := by
  refine NatIso.ofComponents (component α β hF hG hα hβ) ?_
  intro X Y f
  obtain ⟨g,hg⟩ := resolve_map (I X) (I Y) (i X) (hi X) (i Y) f
  have hf := factors hg hF
  have hg' := factors hg hG
  rw [F.map_comp, F.map_comp] at hf
  rw [G.map_comp, G.map_comp] at hg'
  have := hG (i X) (hi X)
  have := hG (i Y) (hi Y)
  apply (cancel_mono (G.map (i Y))).mp
  simp only [component, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, hg', IsIso.inv_hom_id_assoc]
  rw [← Category.assoc, hf, Category.assoc, cmp_natural α β hα hβ]

/-- Compatibility with the two given maps before passage to injectives. -/
theorem iso_fac : α ≫ (iso α β hF hG hα hβ).hom = β := by
  apply NatTrans.ext
  funext X
  have := hG (i X) (hi X)
  simp only [NatTrans.comp_app, Category.assoc, I, iso, NatIso.ofComponents_hom_app, component, cmp,
    Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, ← α.naturality_assoc,
    IsIso.hom_inv_id_assoc, β.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]

end
end BinomialPowerSums.InjectiveComparison
