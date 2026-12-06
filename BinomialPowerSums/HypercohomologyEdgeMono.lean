import BinomialPowerSums.HypercohomologyOpenRestriction
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! # The degree-one edge injection

For a nonnegative complex, the cone of an injective resolution starts in
degree -1. Its exactness in degree zero is therefore a left exact sequence.
Evaluation on any open preserves this much exactness. Consequently a closed
section represents zero in degree-one hypercohomology precisely when its
ordinary cohomology class is already zero.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory Limits Functor HomologicalComplex CochainComplex Pretriangulated Opposite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

private theorem mono_of_functorIso {C D : Type*} [Category* C] [Category* D]
    {L M : C ⥤ D} (e : L ≅ M) {X Y : C} (f : X ⟶ Y) (_ : Mono (M.map f)) : Mono (L.map f) :=
  mono_of_mono_fac (e.hom.naturality f)

private theorem mono_comp_explicit {C : Type*} [Category* C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (_ : Mono f) (_ : Mono g) : Mono (f ≫ g) := mono_comp f g

section
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

private theorem resolution_cone_exact {V W : CochainComplex C ℤ} (f : V ⟶ W) (hf : QuasiIso f) (q : ℤ) :
    (mappingCone f).ExactAt q := by
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have hq : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso C f).mpr hf
  have hz : IsZero T.obj₃ := Triangle.isZero₃_of_isIso₁ T ht hq
  rw [exactAt_iff_isZero_homology]
  exact IsZero.of_iso ((DerivedCategory.homologyFunctor C q).map_isZero hz)
    ((DerivedCategory.homologyFunctorFactors C q).app _).symm

/-- Left exactness suffices to preserve injectivity in degree one for a
quasi-isomorphism of nonnegative complexes. -/
theorem mono_cohomology_one_map_resolution (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    {V W : CochainComplex C ℤ} [V.IsStrictlyGE 0] [W.IsStrictlyGE 0] (f : V ⟶ W) (hf : QuasiIso f) :
    Mono (homologyMap ((L.mapHomologicalComplex _).map f) 1) := by
  let E := mappingCone f
  have he := resolution_cone_exact f hf
  have h : IsZero (E.X (-2)) := (mappingCone.isZero_X_iff f _).mpr
    ⟨V.isZero_of_isStrictlyGE 0 (-2+1) (by decide),W.isZero_of_isStrictlyGE 0 (-2)⟩
  let A := ShortComplex.mk _ _ (E.d_comp_d (-2) (-1) 0)
  let S := ShortComplex.mk _ _ (E.d_comp_d (-1) 0 1)
  have ha : A.Exact := (exactAt_iff' E (-2) (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by decide))
    ((ComplexShape.up ℤ).next_eq' (by decide))).mp (he _)
  have hs : S.Exact := (exactAt_iff' E (-1) 0 1 ((ComplexShape.up ℤ).prev_eq' (by decide))
    ((ComplexShape.up ℤ).next_eq' (by decide))).mp (he _)
  have hm : Mono S.f := (A.exact_iff_mono (h.eq_of_src _ _)).mp ha
  have hE : ((L.mapHomologicalComplex _).obj E).ExactAt 0 := by
    apply (exactAt_iff' _ (-1) 0 1 ((ComplexShape.up ℤ).prev_eq' (by decide))
      ((ComplexShape.up ℤ).next_eq' (by decide))).mpr
    change (S.map L).Exact
    exact (((Functor.preservesFiniteLimits_tfae L).out 1 3 rfl rfl).mpr inferInstance S ⟨hs,hm⟩).1
  let g := (L.mapHomologicalComplex _).map f
  let e := mappingCone.mapHomologicalComplexIso f L
  have hg : IsZero ((mappingCone g).homology 0) := IsZero.of_iso
    ((exactAt_iff_isZero_homology _ _).mp hE) (((homologyFunctor _ _ _).mapIso e).symm)
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle g)
  have hz : IsZero ((DerivedCategory.homologyFunctor D 0).obj T.obj₃) :=
    IsZero.of_iso hg ((DerivedCategory.homologyFunctorFactors D 0).app _)
  have ht : Mono ((DerivedCategory.homologyFunctor D 1).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T
      (DerivedCategory.mappingCone_triangle_distinguished g) 0 1).mpr (hz.eq_of_src _ _)
  exact mono_of_functorIso (DerivedCategory.homologyFunctorFactors D 1).symm g ht

end

variable {k : Type u} [Field k] {X : TopCat.{u}}
private instance sectionLimits (U : TopologicalSpace.Opens X) : PreservesLimits (sections k U) :=
  inferInstanceAs (PreservesLimits (sheafToPresheaf _ (ModuleCat k) ⋙ (evaluation _ _).obj (op U)))

private def factors (U : TopologicalSpace.Opens X) (q : ℤ) :
    (HomotopyCategory.quotient (Sheaves k X) (.up ℤ) ⋙ (sections k U).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor (ModuleCat k) q) ≅
      ((sections k U).mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor (ModuleCat k) (.up ℤ) q) :=
  isoWhiskerLeft (HomotopyCategory.quotient _ _ ⋙ (sections k U).mapHomotopyCategory _)
    (DerivedCategory.homologyFunctorFactorsh _ q) ≪≫
  isoWhiskerRight ((sections k U).mapHomotopyCategoryFactors _) (HomotopyCategory.homologyFunctor _ _ q) ≪≫
  isoWhiskerLeft ((sections k U).mapHomologicalComplex _) (HomotopyCategory.homologyFunctorFactors _ _ q)

/-- On every open, the canonical edge map from ordinary first cohomology
of the sections to first hypercohomology is injective. -/
theorem mono_comparison_one (F : CochainComplex.Plus (Sheaves k X)) [F.obj.IsStrictlyGE 0]
    (U : TopologicalSpace.Opens X) : Mono (comparison F U 1) := by
  obtain ⟨I,hI,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective F 0
  let J := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  let j := (HomotopyCategory.Plus.quotient _).map i
  have : IsIso (DerivedCategory.Plus.Qh.map j) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) j
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  let Γ := sections k U
  let H := DerivedCategory.Plus.ι (C := ModuleCat k) ⋙ DerivedCategory.homologyFunctor (ModuleCat k) 1
  let src := Γ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let tgt := DerivedCategory.Plus.Qh ⋙ Γ.rightDerivedFunctorPlus
  let η := Γ.rightDerivedFunctorPlusUnit
  have : J.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
    rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
    exact hI
  have hm := mono_cohomology_one_map_resolution Γ i.hom hi
  have hsrc : Mono (H.map (src.map j)) := mono_of_functorIso (factors U 1) i.hom hm
  have his : IsIso (η.app ((HomotopyCategory.Plus.quotient _).obj J)) := inferInstance
  have hJ : IsIso (H.map (η.app ((HomotopyCategory.Plus.quotient _).obj J))) := H.map_isIso _
  have he := congrArg H.map (η.naturality j)
  simp only [Functor.map_comp] at he
  have hη : Mono (H.map (η.app ((HomotopyCategory.Plus.quotient _).obj F))) := mono_of_mono_fac he.symm
  unfold comparison
  exact mono_comp_explicit _ _ inferInstance hη

end
end BinomialPowerSums.OpenHypercohomology
