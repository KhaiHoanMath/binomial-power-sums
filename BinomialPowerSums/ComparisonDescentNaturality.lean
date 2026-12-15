import BinomialPowerSums.DerivedMayerVietoris
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Equivariance of the connecting map on a two-open resolution

Use the canonical snake connecting morphism on sections of a single
resolution. The same map commutes with every endomorphism of that
resolution, even when different endomorphisms do not commute.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
noncomputable section
universe u
variable {X : TopCat.{u}} {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
attribute [local instance] HasDerivedCategory.standard

variable {F : CochainComplex.Plus (Sheaves K X)} (U V : Opens X)

abbrev sectionAction (U : Opens X) (b : F ⟶ F) : sectionComplex F U ⟶ sectionComplex F U :=
  ((sections K U).mapHomologicalComplex (.up ℤ)).map b.hom

theorem sectionAction_res {U V : Opens X} (i : V ⟶ U) (b : F ⟶ F) :
    sectionAction U b ≫ resC F i = resC F i ≫ sectionAction V b := by
  ext n : 1
  exact ((b.hom.f n).hom.naturality i.op).symm

def unionEnd (b : F ⟶ F) : unionSectionSequence F U V ⟶ unionSectionSequence F U V where
  τ₁ := sectionAction (U ⊔ V) b
  τ₂ := biprod.map (sectionAction U b) (sectionAction V b)
  τ₃ := sectionAction (U ⊓ V) b
  comm₁₂ := by
    change _ ≫ biprod.lift _ _ = biprod.lift _ _ ≫ _
    apply biprod.hom_ext
    · simp only [Category.assoc,biprod.lift_fst,biprod.map_fst,biprod.lift_fst_assoc]
      exact sectionAction_res _ b
    · simp only [Category.assoc,biprod.lift_snd,biprod.map_snd,biprod.lift_snd_assoc]
      exact sectionAction_res _ b
  comm₂₃ := by
    change _ ≫ biprod.desc _ _ = biprod.desc _ _ ≫ _
    apply biprod.hom_ext'
    · simp only [biprod.inl_map_assoc,biprod.inl_desc,biprod.inl_desc_assoc]
      exact sectionAction_res _ b
    · simp only [biprod.inr_map_assoc,biprod.inr_desc,biprod.inr_desc_assoc,
        Preadditive.comp_neg,Preadditive.neg_comp]
      exact congrArg Neg.neg (sectionAction_res _ b)

variable (hF : ∀ n, Injective (F.obj.X n)) (i j : ℤ) (hij : i+1=j)

abbrev sectionH (F : CochainComplex.Plus (Sheaves K X)) (U : Opens X) (i : ℤ) :=
  (sectionComplex F U).homology i

abbrev onSections (U : Opens X) (i : ℤ) (b : F ⟶ F) := homologyMap (sectionAction U b) i

def connecting : sectionH F (U ⊓ V) i ⟶ sectionH F (U ⊔ V) j :=
  (unionSectionSequence_shortExact F U V hF).δ i j hij

theorem connecting_natural (b : F ⟶ F) :
    connecting U V hF i j hij ≫ onSections (U ⊔ V) j b =
      onSections (U ⊓ V) i b ≫ connecting U V hF i j hij :=
  HomologySequence.δ_naturality (unionEnd U V b)
    (unionSectionSequence_shortExact F U V hF)
    (unionSectionSequence_shortExact F U V hF) i j hij

private theorem zero_pair {A B C : CochainComplex (ModuleCat.{u} K) ℤ}
    (f : A ⟶ B) (g : A ⟶ C) (q : ℤ) (x : A.homology q) :
    homologyMap (biprod.lift f g) q x = 0 ↔ homologyMap f q x = 0 ∧ homologyMap g q x = 0 := by
  constructor
  · intro h
    have hp {D : CochainComplex (ModuleCat.{u} K) ℤ} (l : B ⊞ C ⟶ D) :
        homologyMap (biprod.lift f g ≫ l) q x = 0 := by
      rw [homologyMap_comp,ModuleCat.comp_apply,h,map_zero]
    exact ⟨by simpa only [biprod.lift_fst] using hp biprod.fst,
      by simpa only [biprod.lift_snd] using hp biprod.snd⟩
  · rintro ⟨hf,hg⟩
    have he : biprod.lift f g = f ≫ biprod.inl + g ≫ biprod.inr := by
      apply biprod.hom_ext <;> simp
    have add_app (f g : A.homology q ⟶ (B ⊞ C).homology q) : (f+g) x = f x + g x := rfl
    rw [he,homologyMap_add,homologyMap_comp,homologyMap_comp,
      add_app,ModuleCat.comp_apply,ModuleCat.comp_apply,hf,hg,map_zero,map_zero,zero_add]

theorem connecting_range (x : sectionH F (U ⊔ V) j) :
    (∃ y, connecting U V hF i j hij y = x) ↔
      homologyMap (resC F (homOfLE le_sup_left : U ⟶ U ⊔ V)) j x = 0 ∧
      homologyMap (resC F (homOfLE le_sup_right : V ⟶ U ⊔ V)) j x = 0 := by
  have hh := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    ((unionSectionSequence_shortExact F U V hF).homology_exact₁ i j hij)
  rw [← zero_pair]
  exact SetLike.ext_iff.mp hh x

end
end BinomialPowerSums.OpenHypercohomology
