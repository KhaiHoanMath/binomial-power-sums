import BinomialPowerSums.AffineHypercohomologyMap

/-! # The affine derived comparison in degree zero

For a complex concentrated in nonnegative degrees, degree-zero cohomology
is a kernel. The global sections functor preserves this kernel in a
nonnegative injective resolution. Naturality of the comparison unit then
shows that degree-zero global cohomology agrees with sheaf hypercohomology.
-/

namespace BinomialPowerSums.AffineRegular
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor RelativeTopDeRham
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A]
private abbrev ChartSheaves := VectorSheaf K A
private abbrev G := globalSectionsFunctor K A
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private instance globalSections_preservesLimits : PreservesLimits (G (K := K) (A := A)) :=
  inferInstanceAs (PreservesLimits (sheafToPresheaf _ (ModuleCat K) ⋙
    (evaluation _ _).obj (Opposite.op ⊤)))

private theorem preservesLowest (S : ShortComplex (ChartSheaves (K := K) (A := A))) (hs : IsZero S.X₁) :
    G.PreservesLeftHomologyOf S where
  isPreservedBy h := ⟨inferInstance, preservesCokernel_zero' _ h.f' (hs.eq_of_src _ _)⟩

private theorem quasiIsoAt_zero_sections (V W : CochainComplex (ChartSheaves (K := K) (A := A)) ℤ)
    [V.IsStrictlyGE 0] [W.IsStrictlyGE 0] (f : V ⟶ W) (hf : QuasiIso f) :
    QuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map f) 0 := by
  have hpres (V : CochainComplex (ChartSheaves (K := K) (A := A)) ℤ) [V.IsStrictlyGE 0] :
      G.PreservesLeftHomologyOf (V.sc 0) := by
    apply preservesLowest
    change IsZero (V.X ((ComplexShape.up ℤ).prev 0))
    rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)]
    exact V.isZero_of_isStrictlyGE 0 (-1)
  let := hpres V
  let := hpres W
  have hq : QuasiIsoAt f 0 := hf.quasiIsoAt 0
  rw [quasiIsoAt_iff] at hq ⊢
  exact ShortComplex.quasiIso_map_of_preservesLeftHomology G
    ((HomologicalComplex.shortComplexFunctor _ _ 0).map f)

private def ordinaryCohomologyFactors (q : ℤ) :
    (HomotopyCategory.quotient (ChartSheaves (K := K) (A := A)) (.up ℤ) ⋙ G.mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor (ModuleCat K) q) ≅
      (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor (ModuleCat K) (.up ℤ) q) :=
  isoWhiskerLeft (HomotopyCategory.quotient _ _ ⋙ G.mapHomotopyCategory _) (DerivedCategory.homologyFunctorFactorsh _ q) ≪≫
    isoWhiskerRight (G.mapHomotopyCategoryFactors _) (HomotopyCategory.homologyFunctor _ _ q) ≪≫
    isoWhiskerLeft (G.mapHomologicalComplex _) (HomotopyCategory.homologyFunctorFactors _ _ q)

/-- In degree zero, all nonnegative complexes of affine vector sheaves have
the same ordinary and derived global cohomology. -/
theorem isIso_comparisonOnCohomology_zero (F : CochainComplex (VectorSheaf K A) ℕ) :
    IsIso (comparisonOnCohomology F 0) := by
  obtain ⟨I, hI, i, hi⟩ := exists_injectiveResolution F
  let j := (HomotopyCategory.Plus.quotient _).map i
  have hq : IsIso (DerivedCategory.Plus.Qh.map j) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) j
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  let Γ := globalSectionsFunctor K A
  let H := DerivedCategory.Plus.ι (C := ModuleCat K) ⋙ DerivedCategory.homologyFunctor (ModuleCat K) 0
  let src := Γ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let tgt := DerivedCategory.Plus.Qh ⋙ Γ.rightDerivedFunctorPlus
  let η := Γ.rightDerivedFunctorPlusUnit
  have hs : IsIso (H.map (src.map j)) := by
    apply (NatIso.isIso_map_iff (ordinaryCohomologyFactors (K := K) (A := A) 0) i.hom).mpr
    have : ((InjectiveObject.ι _).mapCochainComplexPlus.obj I).obj.IsStrictlyGE 0 := by
      change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
      rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
      exact hI
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (quasiIsoAt_zero_sections _ _ i.hom hi)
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

/-- The chart's comparison from coordinate cohomology is an isomorphism in degree zero. -/
theorem isIso_chartCohomologyComparison_zero {t c d : ℕ}
    (B : MvPolynomial (RelativeTopDeRham.Index t c) K) (e : RelativeTopDeRham.Index t c ≃ Fin d) :
    IsIso (chartCohomologyComparison B e 0) := by
  let := isIso_comparisonOnCohomology_zero (chartSheafComplex B e)
  dsimp only [chartCohomologyComparison]
  infer_instance

/-- On the zero-dimensional chart, its top divergence quotient computes
true degree-zero hypercohomology of the relative form sheaf. -/
def pointTopHypercohomologyIso (B : MvPolynomial (Index 0 0) K) :
    ModuleCat.of K (OpenTop B) ≅ hypercohomology (chartSheafComplex B finSumFinEquiv) 0 := by
  let C := chartAlgebraComplex B finSumFinEquiv
  let S := C.sc' 0 0 1
  have hf : S.f = 0 := C.shape 0 0 (by decide)
  have hg : S.g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    funext v
    exact Fin.elim0 (v 0)
  let a := C.homologyIsoSc' 0 0 1 (by simp)
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
  let b := (ShortComplex.HomologyData.ofZeros S hf hg).left.homologyIso
  let := isIso_chartCohomologyComparison_zero B finSumFinEquiv
  exact (pointCohomologyEquiv B).toModuleIso.symm ≪≫ (a ≪≫ b).symm ≪≫
    asIso (chartCohomologyComparison B finSumFinEquiv 0)


end
end BinomialPowerSums.AffineRegular
