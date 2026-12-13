import BoundaryStrata.GlobalComparison
import BinomialPowerSums.ResolvedComplementMorphisms
import BinomialPowerSums.ProjectiveFaceClosure
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36
import Hironaka.Scheme.BlowUpSequence.StrictTransformIntegral
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedRegWindow

/-! # Compactifying an arbitrary smooth integral affine variety

A finite type algebra embeds in affine space. Its scheme-theoretic image
in projective space is an integral proper compactification. Strong
resolution preserves its entire smooth affine open. A second boundary
resolution therefore supplies an SNC compactification of that original
open, without requiring it to be a principal open in affine space.
-/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData
open RelativeTopDeRham ProjectivePolynomialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

variable {k : Type} [Field k] [CharZero k]

private theorem integral_image {U X : Scheme} (j : U ⟶ X)
    [QuasiCompact j] [IsIntegral U] : IsIntegral j.image := by
  have he : j.ker = vanishingIdeal (.closure (j '' (⊤ : Set U))) := by
    calc j.ker = (⊥ : U.IdealSheafData).map j := (map_bot j).symm
         _ = (vanishingIdeal (⊤ : TopologicalSpace.Closeds U)).map j := by
           rw [vanishingIdeal_top,nilradical_eq_bot]
         _ = _ := map_vanishingIdeal j ⊤
  have : IsReduced j.image := by
    change IsReduced j.ker.subscheme
    rw [he]
    exact Hironaka.Resolution.isReduced_subscheme_vanishingIdeal _
  have : IrreducibleSpace j.image := by
    apply (irreducibleSpace_def _).mpr
    have h := ((IrreducibleSpace.isIrreducible_univ U).image j.toImage
      j.toImage.continuous.continuousOn).closure
    rw [Set.image_univ, j.toImage.denseRange.closure_range] at h
    exact h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem blowup_integral {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (D : X.IdealSheafData) [Nonempty D.blowUp] : IsIntegral D.blowUp := by
  have hD : D ≠ ⊥ := by
    intro he
    obtain ⟨x⟩ := (inferInstance : Nonempty D.blowUp)
    have h := Scheme.IdealSheafData.blowUp.isEmpty_bot (X := X)
    rw [← he] at h
    exact @IsEmpty.false D.blowUp h x
  have hbot : IsIntegral (⊥ : X.IdealSheafData).subscheme := by
    have : IsIso (⊥ : X.IdealSheafData).subschemeι :=
      (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
    exact IsIntegral.of_isIso (inv (⊥ : X.IdealSheafData).subschemeι)
  have h := isIntegral_strictTransform_subscheme D (⊥ : X.IdealSheafData)
    (by simpa only [le_bot_iff] using hD)
  have he : (⊥ : X.IdealSheafData).strictTransform D = ⊥ := by
    change ((⊥ : X.IdealSheafData).comap D.blowUpπ).saturate D.exceptionalDivisor = ⊥
    rw [comap_bot]
    exact saturate_bot_of_isInvertible (Scheme.IdealSheafData.blowUp.isInvertible_comap_π D)
  rw [he] at h
  have : IsIso (⊥ : D.blowUp.IdealSheafData).subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
  exact @IsIntegral.of_isIso _ _ h (⊥ : D.blowUp.IdealSheafData).subschemeι inferInstance

private theorem last_integral : ∀ {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (S : BlowUpSequence X) [Nonempty S.last], IsIntegral S.last
  | X, _, _, .nil _, _ => by change IsIntegral X; infer_instance
  | _, _, _, .cons _ D rest, hne => by
    have : Nonempty rest.last := hne
    have : Nonempty D.blowUp := hne.map rest.composite
    have : IsIntegral D.blowUp := blowup_integral D
    have : IsLocallyNoetherian D.blowUp := Scheme.IdealSheafData.blowUp.isLocallyNoetherian D
    exact last_integral rest

omit [CharZero k] in
private theorem range_smooth {U X : Scheme} (j : U ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation p] [Smooth (j ≫ p)] :
    j.opensRange ≤ p.smoothLocus := by
  rintro _ ⟨x,rfl⟩
  have h : x ∈ j ⁻¹ᵁ p.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
  exact h

/-- Every smooth integral affine variety admits a dense open immersion
into a smooth proper variety over its original characteristic-zero field.
The original affine open is preserved by the resolution. -/
theorem smooth_affine_compactification (A : Type) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra.Smooth k A] [IsDomain A] :
    ∃ (Y : Scheme) (p : Y ⟶ Spec (.of k)) (j : Spec (.of A) ⟶ Y),
      IsIntegral Y ∧ Smooth p ∧ IsProper p ∧ IsOpenImmersion j ∧ IsDominant j ∧
      j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  obtain ⟨n, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k) (S := A)).mp
    (inferInstanceAs (Algebra.FiniteType k A))
  let a := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have : IsClosedImmersion a := IsClosedImmersion.spec_of_surjective _ hφ
  let i := a ≫ affineInclusion (Fin n) k
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  have : IsImmersion i := by dsimp only [i]; infer_instance
  have : IsIntegral i.image := integral_image i
  let p := i.imageι ≫ structureMap (Option (Fin n)) k
  have : IsProper p := by dsimp only [p]; infer_instance
  have hi : i.toImage ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    dsimp only [p]
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    dsimp only [i]
    rw [Category.assoc,affineInclusion_over,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext φ.commutes
  have : Smooth (i.toImage ≫ p) := by
    rw [hi,HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  let X : AlgScheme k := AlgScheme.ofHom p inferInstance inferInstance
  obtain ⟨S,hS⟩ := exists_strong_resolution X
  have : IsIso (S.composite ∣_ p.smoothLocus) := hS.isIso_restrict_smoothLocus
  have : IsIso (S.composite ∣_ i.toImage.opensRange) :=
    Hironaka.Sequence.isIso_restrict_of_le S.composite (range_smooth i.toImage p)
  let j := liftedOpen i.toImage S.composite
  have : Nonempty S.last := (inferInstance : Nonempty (Spec (.of A) : Scheme)).map j
  have : IsNoetherian i.image := p.isNoetherian_of_field
  have : IsIntegral S.last := last_integral S
  have : IsProjective S.composite := hS.isProjective
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  refine ⟨S.last,S.composite ≫ p,j,inferInstance,hS.smooth,inferInstance,inferInstance,inferInstance,?_⟩
  dsimp only [j]
  rw [liftedOpen_over_assoc]
  exact hi

/-- A compactification of a specified affine algebra, including its original
structure morphism. The whole affine scheme is the specified dense open. -/
structure AffineCompactification (A : Type) [CommRing A] [Algebra k A] where
  ambient : Scheme
  toBase : ambient ⟶ Spec (.of k)
  openMap : Spec (.of A) ⟶ ambient
  integral : IsIntegral ambient
  smooth : Smooth toBase
  proper : IsProper toBase
  open_immersion : IsOpenImmersion openMap
  dominant : IsDominant openMap
  over_base : openMap ≫ toBase = Spec.map (CommRingCat.ofHom (algebraMap k A))

attribute [instance] AffineCompactification.integral AffineCompactification.smooth
  AffineCompactification.proper AffineCompactification.open_immersion
  AffineCompactification.dominant

/-- The smooth proper compactification is constructed from finite type,
smoothness, and integrality, with no compactification hypothesis. -/
def affineCompactification (A : Type) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra.Smooth k A] [IsDomain A] :
    AffineCompactification (k := k) A :=
  Classical.choice <| by
    obtain ⟨Y,p,j,hi,hs,hp,hj,hd,ho⟩ := smooth_affine_compactification (k := k) A
    exact ⟨⟨Y,p,j,hi,hs,hp,hj,hd,ho⟩⟩

namespace AffineCompactification
variable {A : Type} [CommRing A] [Algebra k A] (M : AffineCompactification (k := k) A)

/-- Resolving the complement leaves the entire specified affine scheme
unchanged and gives its genuine simple normal-crossing boundary. -/
def resolution : ResolvedOpen M.openMap M.toBase := resolvedOpen M.openMap M.toBase

@[reassoc]
theorem resolution_open_over : M.resolution.openMap ≫ M.resolution.toBase =
    Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
  M.resolution.openMap_over.trans M.over_base

instance [IsDomain A] : IsIntegral M.resolution.sequence.last := by
  have : IsNoetherian M.ambient := M.toBase.isNoetherian_of_field
  have : Nonempty M.resolution.sequence.last :=
    (inferInstance : Nonempty (Spec (.of A) : Scheme)).map M.resolution.openMap
  exact last_integral M.resolution.sequence

omit [CharZero k] in
/-- The compactification has exactly the relative dimension of its
original nonempty smooth affine open. -/
theorem relative_dimension [IsDomain A] (n : ℕ)
    [SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap k A)))] :
    SmoothOfRelativeDimension n M.toBase := by
  obtain ⟨m,hm⟩ := Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace M.toBase
  have ho : SmoothOfRelativeDimension m (M.openMap ≫ M.toBase) := by
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := m) M.openMap M.toBase)
  rw [M.over_base] at ho
  have he := SmoothOfRelativeDimension.eq_of_nonempty
    (Spec.map (CommRingCat.ofHom (algebraMap k A))) (n := m) (m := n)
  rwa [he] at hm

/-- Boundary resolution also preserves the exact relative dimension. -/
theorem resolution_relative_dimension [IsDomain A] (n : ℕ)
    [SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap k A)))] :
    SmoothOfRelativeDimension n M.resolution.toBase := by
  have : Smooth M.resolution.toBase := M.resolution.smooth
  obtain ⟨m,hm⟩ := Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace M.resolution.toBase
  have ho : SmoothOfRelativeDimension m (M.resolution.openMap ≫ M.resolution.toBase) := by
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := m) M.resolution.openMap M.resolution.toBase)
  rw [M.resolution_open_over] at ho
  have he := SmoothOfRelativeDimension.eq_of_nonempty
    (Spec.map (CommRingCat.ofHom (algebraMap k A))) (n := m) (m := n)
  rwa [he] at hm

end AffineCompactification

end
end BinomialPowerSums.BoundaryResolution
