import BinomialPowerSums.DixonProperPeriod
import BinomialPowerSums.RelativeKaehlerSheaf
import BinomialPowerSums.SplitExteriorPullback
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify

/-! # Vanishing of higher relative forms on the smooth proper Dixon cubic

The full affine charts have cyclic relative cotangent module. The same is
true on every principal subopen by localization. These subopens form a basis
of the projective curve, so the sheafifications of the higher exterior
powers of the rings of regular sections vanish.
-/
namespace BinomialPowerSums.SchemeForms
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace KaehlerDifferential
open ProductLogResidue.SplitLaurent
noncomputable section
universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Pullback of an exterior Kähler power along an explicit algebra homomorphism. -/
def pullExterior (f : A →ₐ[K] B) (n : ℕ) :
    (⋀[A]^n Ω[A⁄K]) →ₗ[K] (⋀[B]^n Ω[B⁄K]) :=
  letI := f.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  (exteriorPullback K A B n).restrictScalars K

private theorem pullExterior_generator (f : A →ₐ[K] B) (n : ℕ) (a : A) (g : Fin n → A) :
    pullExterior f n (a • exteriorPower.ιMulti A n (fun i => D K A (g i))) =
      f a • exteriorPower.ιMulti B n (fun i => D K B (f (g i))) := by
  let := f.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  change exteriorPullback K A B n (a • _) = _
  rw [map_smul,exteriorPullback_wedge]
  simp only [map_D]
  rfl

/-- Exterior powers of Kähler differentials as a vector-space-valued functor. -/
def exteriorFunctor (K : Type u) [Field K] (n : ℕ) : CommAlgCat.{u} K ⥤ ModuleCat.{u} K where
  obj A := ModuleCat.of K (⋀[A]^n Ω[A⁄K])
  map f := ModuleCat.ofHom (pullExterior f.hom n)
  map_id A := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply ext_on_exact_generators
    intro a g
    exact pullExterior_generator _ n a g
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply ext_on_exact_generators
    intro a h
    change pullExterior (g.hom.comp f.hom) n _ = pullExterior g.hom n (pullExterior f.hom n _)
    simp only [pullExterior_generator,AlgHom.comp_apply]

abbrev exteriorSheaf {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).obj
    (regularAlgebras p ⋙ exteriorFunctor K n)

theorem exterior_subsingleton_of_cyclic {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (v : M) (hv : Submodule.span R {v} = ⊤) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (⋀[R]^n M) := by
  have h := exteriorPower.ιMulti_span_of_span R n M hv
  have hz : (⊤ : Submodule R (⋀[R]^n M)) ≤ ⊥ := by
    rw [← h,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    have he (i : Fin n) : w i=v := hw (Set.mem_range_self i)
    have h₀ : 0 < n := by omega
    have h₁ : 1 < n := by omega
    exact (exteriorPower.ιMulti R n).map_eq_zero_of_eq w
      ((he ⟨0,h₀⟩).trans (he ⟨1,h₁⟩).symm) (fun h => by have := congrArg Fin.val h; simp at this)
  exact ⟨fun a b => (hz (Submodule.mem_top : a ∈ ⊤)).trans (hz (Submodule.mem_top : b ∈ ⊤)).symm⟩

/-- The same generator spans after localization at any multiplicative set. -/
theorem localized_cyclic (M : Submonoid A) [Algebra A B] [IsScalarTower K A B] [IsLocalization M B]
    (v : Ω[A⁄K]) (hv : Submodule.span A {v}=⊤) :
    Submodule.span B {map K K A B v}=⊤ := by
  simpa only [Set.image_singleton] using span_eq_top_of_isLocalizedModule B M (map K K A B) hv

theorem cyclic_of_algEquiv (e : A ≃ₐ[K] B) (v : Ω[A⁄K]) (hv : Submodule.span A {v}=⊤) :
    Submodule.span B {pullOne e.toAlgHom v}=⊤ := by
  apply top_unique
  intro w _
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (hv ▸ (Submodule.mem_top : pullOne e.symm.toAlgHom w ∈ (⊤ : Submodule A Ω[A⁄K])))
  apply Submodule.mem_span_singleton.mpr
  refine ⟨e a,?_⟩
  calc
    _ = pullOne e.toAlgHom (a • v) := (pullOne_smul e.toAlgHom a v).symm
    _ = pullOne e.toAlgHom (pullOne e.symm.toAlgHom w) := congrArg (pullOne e.toAlgHom) ha
    _ = pullOne (e.toAlgHom.comp e.symm.toAlgHom) w := (pullOne_comp _ _ _).symm
    _ = w := by simpa using pullOne_id (K:=K) w

/-- Sheafification of a vector-space presheaf vanishes when its sections vanish
on a neighborhood basis at every point. -/
theorem sheafification_zero_of_locally_zero {X : TopCat.{u}}
    (F : X.Presheaf (ModuleCat.{u} K))
    (h : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V ≤ U, x ∈ V ∧ Subsingleton (F.obj (op V))) :
    IsZero ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).obj F) := by
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
  intro x
  let m := (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} K) x).map
    (toSheafify (Opens.grothendieckTopology X) F)
  have : IsIso m := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ F
  have hz : IsZero (F.stalk x) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    have zero (a : F.stalk x) : a=0 := by
      obtain ⟨U,hx,s,rfl⟩ := F.exists_germ_eq a
      obtain ⟨V,hVU,hxV,hV⟩ := h x U hx
      have hm : F.map (homOfLE hVU).op s = 0 := hV.elim _ _
      rw [← F.germ_res_apply (homOfLE hVU) x hxV s,hm,map_zero]
    exact ⟨fun a b => (zero a).trans (zero b).symm⟩
  exact hz.of_iso (asIso m).symm

end
end BinomialPowerSums.SchemeForms

namespace BinomialPowerSums.DixonElliptic.ProjectiveModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open SchemeForms FullAffine
noncomputable section
variable {k : Type} [Field k] (t : k)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every higher relative exterior Kähler sheaf on the actual proper Dixon
model is zero. Thus the term O → Ω¹ is the whole de Rham complex on this
curve, in the sense that all its remaining sheaves vanish. -/
theorem higherSheaf_isZero (hΔ : t^3*(1-27*t)≠0) (n : ℕ) (hn : 2≤n) :
    IsZero (exteriorSheaf (toBase t) n) := by
  have ht : t≠0 := by rintro rfl; simp at hΔ
  let A := FullAffine.Ring t
  apply sheafification_zero_of_locally_zero
  intro x U hx
  obtain ⟨s,y,rfl⟩ := (cover t ht).exists_eq x
  let j := chartMap t s ht
  let := chart_open t s ht
  change j y∈U at hx
  obtain ⟨_,⟨f,rfl⟩,hy,hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R:=A)).isOpen_iff.mp
      (j ⁻¹ᵁ U).isOpen y hx
  let B := Localization.Away f
  let a := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let d := a ≫ j
  let V := d ''ᵁ ⊤
  have hV : V = j ''ᵁ PrimeSpectrum.basicOpen f := by
    change (a ≫ j) ''ᵁ ⊤ = j ''ᵁ _
    rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.opensRange_comp]
    exact congrArg (fun T : (Spec (.of A)).Opens => j ''ᵁ T)
      (Scheme.Hom.opensRange_localizationAway (R := .of A) f)
  refine ⟨V,?_,?_,?_⟩
  · rw [hV]
    exact (j.image_mono hsub).trans (j.image_preimage_le U)
  · rw [hV]
    exact ⟨y,hy,rfl⟩
  · have hd : d ≫ toBase t=Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
      change (_ ≫ chartMap t s ht) ≫ _ = _
      rw [Category.assoc,chart_over,← Spec.map_comp]
      congr 1
    let α := chartCoordinates (toBase t) d hd
    let e := AlgEquiv.ofBijective α (show Function.Bijective α from
      ((Scheme.ΓSpecIso (CommRingCat.of B)).symm ≪≫ (d.appIso ⊤).symm).commRingCatIsoToRingEquiv.bijective)
    let w := KaehlerDifferential.map k k A B (invariantForm t hΔ)
    have hw : Submodule.span B {w}=⊤ :=
      localized_cyclic (B:=B) (Submonoid.powers f) _ (span_invariant t hΔ)
    exact exterior_subsingleton_of_cyclic (pullOne e.toAlgHom w) (cyclic_of_algEquiv e w hw) n hn

end
end BinomialPowerSums.DixonElliptic.ProjectiveModel
