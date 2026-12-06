import BinomialPowerSums.AffineCechLifting
import BinomialPowerSums.AffineHypercohomologyZero
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
/-! # Derived global sections in degree one

For a quasi-isomorphism between nonnegative complexes, the mapping cone
begins in degree minus one with the initial source term. Its degree-zero
and degree-one exactness survive a left exact functor when extensions
beginning in that term have the section-lifting property. Applied to an
injective resolution, this gives the canonical degree-one comparison for
the chart complex of relative differential forms.
-/
namespace BinomialPowerSums.AffineRegular
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CochainComplex HomologicalComplex CategoryTheory.Pretriangulated
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type*} [Category* D] [Abelian D]
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

private theorem exactAt_cone {V W : CochainComplex C ℤ} (f : V ⟶ W) (hf : QuasiIso f) (n : ℤ) :
    (mappingCone f).ExactAt n := by
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have hq : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso C f).mpr hf
  have hz : IsZero T.obj₃ := Triangle.isZero₃_of_isIso₁ T ht hq
  rw [exactAt_iff_isZero_homology]
  exact IsZero.of_iso ((DerivedCategory.homologyFunctor C n).map_isZero hz)
    ((DerivedCategory.homologyFunctorFactors C n).app _).symm

private theorem quasiIsoAt_of_cone {V W : CochainComplex D ℤ} (f : V ⟶ W)
    (h₀ : (mappingCone f).ExactAt 0) (h₁ : (mappingCone f).ExactAt 1) :
    QuasiIsoAt f 1 := by
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have hz (n : ℤ) (h : (mappingCone f).ExactAt n) :
      IsZero ((DerivedCategory.homologyFunctor D n).obj T.obj₃) :=
    IsZero.of_iso ((exactAt_iff_isZero_homology _ _).mp h)
      ((DerivedCategory.homologyFunctorFactors D n).app _)
  have : Epi ((DerivedCategory.homologyFunctor D 1).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T ht 1).mpr ((hz 1 h₁).eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor D 1).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T ht 0 1).mpr ((hz 0 h₀).eq_of_src _ _)
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors D 1) f).mp
    (isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor D 1).map T.mor₁))

/-- Exact extensions by X remain right surjective under the functor. -/
def LiftsExtensions (L : C ⥤ D) (X : C) : Prop :=
  ∀ (S : ShortComplex C), S.ShortExact → (S.X₁ ≅ X) → Epi (L.map S.g)

private theorem exact_map_epi_cycles (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    (Q : ShortComplex C) (h : Epi (L.map Q.toCycles)) : (Q.map L).Exact := by
  let Z := ShortComplex.mk _ _ Q.iCycles_g
  have hz := ShortComplex.exact_of_f_is_kernel Z Q.cyclesIsKernel
  have hZ : (Z.map L).Exact := (((Functor.preservesFiniteLimits_tfae L).out 1 3 rfl rfl).mpr
    inferInstance Z ⟨hz, inferInstanceAs (Mono Q.iCycles)⟩).1
  let g : Q ⟶ Z := ShortComplex.homMk Q.toCycles (𝟙 _) (𝟙 _) (by simp [Z]) (by simp [Z])
  let k := L.mapShortComplex.map g
  have : Epi k.τ₁ := h
  have : IsIso k.τ₂ := by change IsIso (L.map (𝟙 _)); infer_instance
  have : Mono k.τ₃ := by change Mono (L.map (𝟙 _)); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono k).mpr hZ

private theorem preserved_low_cone (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    (E : CochainComplex C ℤ) (hE : ∀ n, E.ExactAt n) (h : IsZero (E.X (-2)))
    (hl : LiftsExtensions L (E.X (-1))) :
    ((L.mapHomologicalComplex _).obj E).ExactAt 0 ∧ ((L.mapHomologicalComplex _).obj E).ExactAt 1 := by
  let A := ShortComplex.mk _ _ (E.d_comp_d (-2) (-1) 0)
  let T := ShortComplex.mk _ _ (E.d_comp_d (-1) 0 1)
  let Q := ShortComplex.mk _ _ (E.d_comp_d 0 1 2)
  have hA : A.Exact := (exactAt_iff' E (-2) (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by decide)) ((ComplexShape.up ℤ).next_eq' (by decide))).mp (hE _)
  have hT : T.Exact := (exactAt_iff' E (-1) 0 1 ((ComplexShape.up ℤ).prev_eq' (by decide)) ((ComplexShape.up ℤ).next_eq' (by decide))).mp (hE _)
  have hQ : Q.Exact := (exactAt_iff' E 0 1 2 ((ComplexShape.up ℤ).prev_eq' (by decide)) ((ComplexShape.up ℤ).next_eq' (by decide))).mp (hE _)
  have hm : Mono T.f := (A.exact_iff_mono (h.eq_of_src _ _)).mp hA
  refine ⟨(exactAt_iff' _ (-1) 0 1 ((ComplexShape.up ℤ).prev_eq' (by decide)) ((ComplexShape.up ℤ).next_eq' (by decide))).mpr ?_,
    (exactAt_iff' _ 0 1 2 ((ComplexShape.up ℤ).prev_eq' (by decide)) ((ComplexShape.up ℤ).next_eq' (by decide))).mpr ?_⟩
  · exact (((Functor.preservesFiniteLimits_tfae L).out 1 3 rfl rfl).mpr inferInstance T ⟨hT,hm⟩).1
  · apply exact_map_epi_cycles L Q
    have hz : T.f ≫ Q.toCycles = 0 := by
      rw [← cancel_mono Q.iCycles, Category.assoc, Q.toCycles_i, zero_comp]
      exact T.zero
    let S := ShortComplex.mk _ _ hz
    let j : S ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) Q.iCycles (by simp [S]) (by simp [S,T,Q])
    have : Epi j.τ₁ := by change Epi (𝟙 _); infer_instance
    have : IsIso j.τ₂ := by change IsIso (𝟙 _); infer_instance
    have : Mono j.τ₃ := by change Mono Q.iCycles; infer_instance
    exact hl S (ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono j).mpr hT)
      hm hQ.epi_toCycles) (Iso.refl _)

/-- A left exact functor preserves degree-one cohomology of a resolution
map when its initial source term has the extension lifting property. -/
theorem quasiIsoAt_one_map_of_lifts (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    (V W : CochainComplex C ℤ) [V.IsStrictlyGE 0] [W.IsStrictlyGE 0]
    (f : V ⟶ W) (hf : QuasiIso f) (hl : LiftsExtensions L (V.X 0)) :
    QuasiIsoAt ((L.mapHomologicalComplex _).map f) 1 := by
  have em : (mappingCone f).X (-1) ≅ V.X 0 :=
    homotopyCofiber.XIsoBiprod f (-1) 0 (by decide) ≪≫
      (isoBiprodZero (W.isZero_of_isStrictlyGE 0 (-1))).symm
  have hn : IsZero ((mappingCone f).X (-2)) := (mappingCone.isZero_X_iff f _).mpr
    ⟨V.isZero_of_isStrictlyGE 0 (-2 + 1) (by decide),W.isZero_of_isStrictlyGE 0 (-2)⟩
  obtain ⟨h₀,h₁⟩ := preserved_low_cone L (mappingCone f) (exactAt_cone f hf) hn
    (fun S hs e => hl S hs (e ≪≫ em))
  let e := mappingCone.mapHomologicalComplexIso f L
  apply quasiIsoAt_of_cone
  all_goals
    apply (exactAt_iff_isZero_homology _ _).mpr
    apply IsZero.of_iso _ (((homologyFunctor _ _ _).mapIso e).symm)
  · exact (exactAt_iff_isZero_homology _ _).mp h₀
  · exact (exactAt_iff_isZero_homology _ _).mp h₁


variable {K A : Type u} [Field K] [CommRing A]
private abbrev ChartSheavesOne := VectorSheaf K A
private abbrev Γ₁ := globalSectionsFunctor K A

private instance gammaLimits : PreservesLimits (Γ₁ (K := K) (A := A)) :=
  inferInstanceAs (PreservesLimits (sheafToPresheaf _ (ModuleCat K) ⋙
    (evaluation _ _).obj (Opposite.op ⊤)))

private def lowCohomologyFactors (q : ℤ) :
    (HomotopyCategory.quotient (ChartSheavesOne (K := K) (A := A)) (.up ℤ) ⋙ Γ₁.mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor (ModuleCat K) q) ≅
      (Γ₁.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor (ModuleCat K) (.up ℤ) q) :=
  isoWhiskerLeft (HomotopyCategory.quotient _ _ ⋙ Γ₁.mapHomotopyCategory _) (DerivedCategory.homologyFunctorFactorsh _ q) ≪≫
    isoWhiskerRight (Γ₁.mapHomotopyCategoryFactors _) (HomotopyCategory.homologyFunctor _ _ q) ≪≫
    isoWhiskerLeft (Γ₁.mapHomologicalComplex _) (HomotopyCategory.homologyFunctorFactors _ _ q)

/-- For a nonnegative complex whose degree-zero sheaf has the lifting
property, the canonical ordinary-to-derived comparison is invertible in
degree one. -/
theorem isIso_comparisonOnCohomology_one (F : CochainComplex (VectorSheaf K A) ℕ)
    (hl : LiftsExtensions (globalSectionsFunctor K A) (F.X 0)) :
    IsIso (comparisonOnCohomology F 1) := by
  obtain ⟨I, hI, i, hi⟩ := exists_injectiveResolution F
  let j := (HomotopyCategory.Plus.quotient _).map i
  have hq : IsIso (DerivedCategory.Plus.Qh.map j) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) j
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  let Γ := globalSectionsFunctor K A
  let H := DerivedCategory.Plus.ι (C := ModuleCat K) ⋙ DerivedCategory.homologyFunctor (ModuleCat K) 1
  let src := Γ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let tgt := DerivedCategory.Plus.Qh ⋙ Γ.rightDerivedFunctorPlus
  let η := Γ.rightDerivedFunctorPlusUnit
  have hs : IsIso (H.map (src.map j)) := by
    apply (NatIso.isIso_map_iff (lowCohomologyFactors (K := K) (A := A) 1) i.hom).mpr
    have : ((InjectiveObject.ι _).mapCochainComplexPlus.obj I).obj.IsStrictlyGE 0 := by
      change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
      rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
      exact hI
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    apply quasiIsoAt_one_map_of_lifts Γ _ _ i.hom hi
    exact fun S hs e => hl S hs (e ≪≫ F.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f 0 = 0 from rfl))
  have ht : IsIso (H.map (tgt.map j)) :=
    H.map_isIso (Γ.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map j))
  have hiI : IsIso (η.app ((HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))) :=
    inferInstance
  have he := congrArg H.map (η.naturality j)
  simp only [Functor.map_comp] at he
  have hη : IsIso (H.map (η.app ((HomotopyCategory.Plus.quotient _).obj
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj I)))) := H.map_isIso _
  apply (isIso_comp_right_iff (H.map (η.app ((HomotopyCategory.Plus.quotient _).obj (boundedSheafComplex F))))
    (H.map (tgt.map j))).mp
  apply (congrArg IsIso he).mp
  infer_instance


open RelativeTopDeRham RelativeFormFaces AffineCechLifting

/-- The chart's degree-one comparison from cohomology of coordinate forms
to derived global sections is an isomorphism. -/
theorem isIso_chartCohomologyComparison_one {t c : ℕ} (B : MvPolynomial (Index t c) K) :
    IsIso (chartCohomologyComparison B finSumFinEquiv 1) := by
  let Γ := globalSectionsFunctor K (OpenRing B)
  have h : LiftsExtensions Γ (chartFormTerm B 0) := by
    intro S hs e
    let T := ShortComplex.mk (e.inv ≫ S.f) S.g (by rw [Category.assoc, S.zero, comp_zero])
    let i : T ≅ S := ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) (by simp [T]) (by simp [T])
    exact chart_epi_sections B 0 T (ShortComplex.shortExact_of_iso i.symm hs) rfl
  have := isIso_comparisonOnCohomology_one (chartSheafComplex B finSumFinEquiv) h
  dsimp only [chartCohomologyComparison]
  infer_instance
end
end BinomialPowerSums.AffineRegular
