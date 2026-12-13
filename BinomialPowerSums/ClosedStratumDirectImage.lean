import BinomialPowerSums.VectorSheafDirectImage
import BinomialPowerSums.ClosedStratumForms

/-! # Exactness of direct image along a closed embedding

A local lift of a section at a point on the closed subspace extends to
a neighborhood in the ambient space by deleting the image of the
complement of its domain. Outside the closed subspace all sections
vanish locally. This proves preservation of epimorphisms. Preservation
of injectives follows from left exactness of the inverse image.
-/

namespace BinomialPowerSums.ClosedForms
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AffineDirectImage
noncomputable section
universe u
variable {K : Type u} [Field K] {X Y : TopCat.{u}} (j : X ⟶ Y)
set_option backward.isDefEq.respectTransparency false

private theorem empty_sections (G : Sh K X) (V : Opens X) (hv : V ≤ ⊥)
    (s t : G.obj.obj (op V)) : s = t :=
  G.eq_of_locally_eq' (fun _ : Empty => V) V (fun _ => 𝟙 V)
    (hv.trans bot_le) s t (fun i => i.elim)

/-- An epimorphism of vector sheaves remains an epimorphism when pushed
forward from a closed subspace. -/
theorem direct_epi (hj : Topology.IsClosedEmbedding j) {F G : Sh K X}
    (f : F ⟶ G) [Epi f] : Epi ((image j).map f) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t y hy
  let P := Opens.map j
  change G.obj.obj (op (P.obj U)) at t
  by_cases h : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := h
    have hl := (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance)
    obtain ⟨V, hV, ⟨s, hs⟩, hx⟩ := hl (P.obj U) t x hy
    let W : Opens Y := U ⊓ ⟨(j '' (V : Set X)ᶜ)ᶜ, (hj.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
    have hW : W ≤ U := inf_le_left
    have hxW : j x ∈ W := ⟨hy, fun ⟨z, hz, he⟩ => hz (hj.injective he ▸ hx)⟩
    have hw : P.obj W = V := by
      ext z
      exact ⟨fun h => by
        by_contra hn
        exact h.2 ⟨z,hn,rfl⟩,
        fun hz => ⟨hV hz, fun ⟨v, hv, he⟩ => hv (hj.injective he ▸ hz)⟩⟩
    refine ⟨W, hW, ?_, hxW⟩
    change ∃ s' : F.obj.obj (op (P.obj W)), f.hom.app (op (P.obj W)) s' =
      G.obj.map (P.map (homOfLE hW)).op t
    let a : P.obj W ⟶ V := homOfLE hw.le
    change f.hom.app (op V) s = G.obj.map (homOfLE hV).op t at hs
    refine ⟨F.obj.map a.op s, ?_⟩
    rw [← ConcreteCategory.comp_apply, f.hom.naturality, ConcreteCategory.comp_apply, hs,
      ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
    rfl
  · let W : Opens Y := U ⊓ ⟨(Set.range j)ᶜ, hj.isClosed_range.isOpen_compl⟩
    have hW : P.obj W ≤ ⊥ := fun x hx => (hx.2 ⟨x,rfl⟩).elim
    exact ⟨W, inf_le_left, ⟨0, empty_sections G _ hW _ _⟩, hy, h⟩

/-- Direct image from a closed subspace preserves homology. -/
theorem direct_homology (hj : Topology.IsClosedEmbedding j) :
    (DerivedOpenDirectImage.direct K j).PreservesHomology := by
  have : (DerivedOpenDirectImage.direct K j).PreservesEpimorphisms :=
    ⟨fun f _ => direct_epi j hj f⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- The direct image of any short exact sequence of sheaf complexes
along a closed embedding is still short exact. -/
theorem direct_shortExact (hj : Topology.IsClosedEmbedding j)
    {S : ShortComplex (CochainComplex (Sh K X) ℕ)} (hS : S.ShortExact) :
    (S.map ((DerivedOpenDirectImage.direct K j).mapHomologicalComplex (.up ℕ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let T := S.map (HomologicalComplex.eval _ _ n)
  let J := DerivedOpenDirectImage.direct K j
  have hT : T.ShortExact := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n
  have : J.PreservesHomology := direct_homology j hj
  have := hT.mono_f
  have := hT.epi_g
  have : Epi (J.map T.g) := direct_epi j hj _
  exact hT.map J

attribute [local instance] HasDerivedCategory.standard

/-- Closed direct image has no higher direct images. -/
theorem isIso_comparison (hj : Topology.IsClosedEmbedding j) (F : CochainComplex (Sh K X) ℕ) :
    IsIso (comparison j F) := by
  let L := DerivedOpenDirectImage.direct K j
  have : L.PreservesHomology := direct_homology j hj
  obtain ⟨I,_,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective (C := Sh K X) (bounded F) 0
  have : QuasiIso i.hom := hi
  have hq := HomologicalComplex.quasiIso_map_of_preservesHomology i.hom L
  let m := (HomotopyCategory.Plus.quotient _).map i
  have hm : IsIso (DerivedCategory.Plus.Qh.map m) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) m
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  let v := (L.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map m
  have hv' : IsIso v := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) _
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff ((L.mapHomologicalComplex _).map i.hom)).mpr hq
  let t := (DerivedCategory.Plus.Qh ⋙ L.rightDerivedFunctorPlus).map m
  have : IsIso t := L.rightDerivedFunctorPlus.map_isIso (DerivedCategory.Plus.Qh.map m)
  let b := L.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj
    ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))
  have : IsIso b := inferInstanceAs (IsIso (L.rightDerivedFunctorPlusUnit.app
    ((HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))))
  apply (isIso_comp_right_iff (comparison j F) t).mp
  change IsIso (L.rightDerivedFunctorPlusUnit.app _ ≫ _)
  rw [← L.rightDerivedFunctorPlusUnit.naturality m]
  exact inferInstanceAs (IsIso (v ≫ b))

/-- Ordinary direct image from a closed subspace preserves derived global sections. -/
def closedSectionsIso (hj : Topology.IsClosedEmbedding j) (F : CochainComplex (Sh K X) ℕ) :
    DivisorialLog.derivedSections (DivisorialLog.directComplex j F) ≅
      DivisorialLog.derivedSections F := by
  let L := DerivedOpenDirectImage.direct K j
  let S := (DerivedOpenDirectImage.sections K Y).rightDerivedFunctorPlus
  letI : L.PreservesInjectiveObjects := VectorSheafImage.direct_injectives K j
  letI := isIso_comparison j hj F
  let e : bounded (DivisorialLog.directComplex j F) ≅ L.mapCochainComplexPlus.obj (bounded F) :=
    ObjectProperty.isoMk _ (DivisorialLog.directExtendIso j F)
  exact (HomotopyCategory.Plus.quotient _ ⋙ DerivedCategory.Plus.Qh ⋙ S).mapIso e ≪≫
    S.mapIso (asIso (comparison j F)) ≪≫ DerivedOpenDirectImage.comparison K j (bounded F)

open AlgebraicGeometry DivisorialLog UniversalExterior

/-- Hypercohomology of the ambient direct image is de Rham cohomology of the
actual closed subscheme, in every integer degree. -/
def directHypercohomologyIso {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K))
    (I : Z.IdealSheafData) (q : ℤ) :
    hypercohomology (ClosedForms.directComplex p I) q ≅
      hypercohomology (sheafDeRhamComplex (I.subschemeι ≫ p)) q :=
  letI := isIso_comparison I.subschemeι.base I.subschemeι.isClosedEmbedding
    (sheafDeRhamComplex (I.subschemeι ≫ p))
  VectorSheafImage.hyperIso K I.subschemeι.base q (sheafDeRhamComplex (I.subschemeι ≫ p))

end
end BinomialPowerSums.ClosedForms
