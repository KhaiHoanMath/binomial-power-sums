import BinomialPowerSums.AffineDirectImageComparison
import BinomialPowerSums.DerivedOpenDirectImage
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# An adapted class for global sections

Positive Ext from the constant rank-one sheaf measures the obstruction to
lifting global sections. For an open embedding we use dimension shifting
on the *source*. Vanishing there for global sections and on the inverse
images of a basis suffices after direct image. This avoids any assumption
that direct image along an open embedding is exact on all sheaves.
-/

namespace BinomialPowerSums.KatzAbsolute
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace
open AffineRegular AffineDirectImage DerivedOpenDirectImage
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Abstract
variable {C : Type 1} [Category.{0} C] [Abelian C] [HasExt.{1} C]
variable (W : C)

/-- Higher Ext vanishing with the first variable fixed. -/
def Vanish (F : C) : Prop := ∀ n : ℕ, ∀ e : Ext W F (n+1), e = 0

theorem Vanish.ofIso {F G : C} (i : F ≅ G) (h : Vanish W F) : Vanish W G := by
  intro n e
  rw [← e.comp_mk₀_id, ← i.inv_hom_id, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero,
    h n (e.comp (Ext.mk₀ i.inv) (add_zero _)), Ext.zero_comp]

theorem Vanish.biprod {F G : C} (h : Vanish W F) (k : Vanish W G) :
    Vanish W (F ⊞ G) := by
  intro n e
  obtain ⟨a,rfl⟩ := Ext.covariant_sequence_exact₂ _
    (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact e (k n _)
  rw [h n a, Ext.zero_comp]

theorem Vanish.sum {ι : Type} [Fintype ι] {F : ι → C} {c : Bicone F}
    (hc : c.IsBilimit) (h : ∀ i, Vanish W (F i)) : Vanish W c.pt := by
  intro n e
  apply (Ext.addEquivBiproduct W hc (n+1)).injective
  rw [map_zero]
  exact funext fun i => h i n _

theorem Vanish.quotient (S : ShortComplex C) (hS : S.ShortExact)
    (h : Vanish W S.X₁) (k : Vanish W S.X₂) : Vanish W S.X₃ := by
  intro n e
  obtain ⟨a,rfl⟩ := Ext.covariant_sequence_exact₃ W hS e rfl (h (n+1) _)
  rw [k n a, Ext.zero_comp]

theorem Vanish.lift (S : ShortComplex C) (hS : S.ShortExact) (h : Vanish W S.X₁)
    (f : W ⟶ S.X₃) : ∃ g : W ⟶ S.X₂, g ≫ S.g = f := by
  obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ W hS (Ext.mk₀ f) rfl (h 0 _)
  refine ⟨Ext.homEquiv₀ a, Ext.homEquiv₀.symm.injective ?_⟩
  rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply,
    ← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  exact ha

/-- A single dimension shift. In degree one the required hypothesis is
the lifting of sections, in higher degrees it is vanishing on the quotient. -/
theorem dimension_shift (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂]
    (hl : ∀ f : W ⟶ S.X₃, ∃ g : W ⟶ S.X₂, g ≫ S.g = f)
    (n : ℕ) (hn : ∀ i, i + 1 = n → ∀ e : Ext W S.X₃ (i+1), e = 0)
    (e : Ext W S.X₁ (n+1)) : e = 0 := by
  obtain ⟨a,rfl⟩ := Ext.covariant_sequence_exact₁ W hS e (Ext.eq_zero_of_injective _) rfl
  cases n with
  | zero =>
    rw [← Ext.mk₀_homEquiv₀_apply a]
    obtain ⟨g,hg⟩ := hl (Ext.homEquiv₀ a)
    rw [← hg, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc, hS.comp_extClass, Ext.comp_zero] <;> rfl
  | succ i => rw [hn i rfl a, Ext.zero_comp]

end Abstract

attribute [local instance] HasExt.standard
variable {X Y : TopCat.{0}}

abbrev VS (X : TopCat.{0}) := X.Sheaf (ModuleCat.{0} ℚ)

private abbrev adj (X : TopCat.{0}) :=
  constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) isTerminalTop

private abbrev one (X : TopCat.{0}) : VS X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

abbrev Acyclic (F : VS X) := Vanish (one X) F

private theorem lift_iff {F G : VS X} (p : F ⟶ G) :
    (∀ f : one X ⟶ G, ∃ g : one X ⟶ F, g ≫ p = f) ↔ Epi ((sections ℚ X).map p) := by
  let W := ModuleCat.of ℚ ℚ
  let e := (adj X).homEquiv W
  let a := (sections ℚ X).map p
  have hn (g : one X ⟶ F) : e G (g ≫ p) = e F g ≫ a :=
    (adj X).homEquiv_naturality_right _ _
  rw [ModuleCat.epi_iff_surjective]
  constructor
  · intro h x
    let m : W ⟶ (sections ℚ X).obj G := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x)
    obtain ⟨g,hg⟩ := h ((e G).symm m)
    refine ⟨e F g 1, ?_⟩
    change (e F g ≫ a) 1 = x
    rw [← hn, hg, Equiv.apply_symm_apply]
    exact one_smul ℚ x
  · intro h f
    obtain ⟨y,hy⟩ := h (e G f 1)
    let m : W ⟶ (sections ℚ X).obj F := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ y)
    refine ⟨(e F).symm m, (e G).injective ?_⟩
    rw [hn, Equiv.apply_symm_apply]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change a (q • y) = e G f q
    rw [map_smul, show a y = _ from hy, ← map_smul]
    change e G f (q * 1) = _
    rw [mul_one]

theorem acyclic_adapted : AdaptedClass (sections ℚ X) Acyclic where
  ofIso := Vanish.ofIso _
  injectives := fun _ _ _ e => e.eq_zero_of_injective
  biprod := Vanish.biprod _
  cokernel := Vanish.quotient _
  epi := fun S hS h => (lift_iff S.g).mp (Vanish.lift _ S hS h)

section Image
variable (j : X ⟶ Y) (hj : Topology.IsOpenEmbedding j)
    {P R : VS X → Prop} (hP : AdaptedClass (direct ℚ j) P)
    (hR : AdaptedClass (sections ℚ X) R)

include hj hP hR in
theorem acyclic_image (F : VS X) (h : P F) (k : R F) : Acyclic ((direct ℚ j).obj F) := by
  let L := direct ℚ j
  have : L.PreservesInjectiveObjects := direct_preserves_injectives ℚ j hj
  have : PreservesFiniteLimits L :=
    inferInstanceAs (PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat ℚ) j))
  intro n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have hs : (S.map L).ShortExact := {
      exact := hS.exact.map_of_mono_of_preservesKernel L hS.mono_f inferInstance
      mono_f := L.map_mono S.f
      epi_g := hP.epi S hS h }
    have : Injective (S.map L).X₂ := L.injective_obj_of_injective (show Injective S.X₂ by
      dsimp [S]
      infer_instance)
    apply dimension_shift _ _ hs ((lift_iff _).mpr (hR.epi S hS k)) n
    exact fun i hi => ih i (by omega) _ (hP.cokernel S hS h (hP.injectives _ (by
      dsimp [S]
      infer_instance))) (hR.cokernel S hS k (hR.injectives _ (by
      dsimp [S]
      infer_instance)))

end Image
end
end BinomialPowerSums.KatzAbsolute
