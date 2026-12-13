import BoundaryStrata.SmoothAffineCompactification
import BoundaryStrata.ProjectiveSpaceBundle
import Hironaka.Scheme.BlowUpSequence.ConcatApi

/-! # Projective modifications of actual projective closures

This construction retains the projective closure and the entire blowup
sequence, in addition to the smooth proper compactification. The strong
resolution and the resolution of its boundary concatenate into one blowup
sequence over that same closure. Their composite modification is therefore
projective, without invoking an unproved composition theorem for arbitrary
projective morphisms.

The target closure is explicitly embedded in finite projective space.
Projectivity of the modification is a relative assertion; it is not
identified here with projectivity of the structural map to the field.
-/

namespace BinomialPowerSums.BoundaryResolution

open AlgebraicGeometry CategoryTheory Scheme ProjectivePolynomialChart
open RelativeTopDeRham
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] [CharZero k]

/-- Strong resolution together with the actual finite projective-space
embedding of its original closure. The source open is the entire specified
affine scheme, over the original field. -/
structure ClosureResolution (A : Type) [CommRing A] [Algebra k A] where
  dimension : ℕ
  closure : Scheme
  embedding : closure ⟶ projectiveSpace (Option (Fin dimension)) k
  closed : IsClosedImmersion embedding
  integral : IsIntegral closure
  sequence : BlowUpSequence closure
  openMap : Spec (.of A) ⟶ sequence.last
  smooth : Smooth (sequence.composite ≫ embedding ≫ structureMap (Option (Fin dimension)) k)
  open_immersion : IsOpenImmersion openMap
  dominant : IsDominant openMap
  over_base : openMap ≫ sequence.composite ≫ embedding ≫
    structureMap (Option (Fin dimension)) k = Spec.map (CommRingCat.ofHom (algebraMap k A))

attribute [instance] ClosureResolution.closed ClosureResolution.integral
  ClosureResolution.open_immersion ClosureResolution.dominant

namespace ClosureResolution

variable {A : Type} [CommRing A] [Algebra k A] (M : ClosureResolution (k := k) A)

/-- The structural morphism of the original projective closure. -/
abbrev closureMap := M.embedding ≫ structureMap (Option (Fin M.dimension)) k

omit [CharZero k] in
/-- The original closure is projective over the field, as witnessed by
its actual closed immersion into finite polynomial projective space. -/
theorem closureMap_projective : IsProjective M.closureMap :=
  ProjectiveEmbedding.projective_of_embedding M.closureMap M.dimension M.embedding rfl

instance : IsProper M.closureMap := by
  dsimp only [closureMap]
  infer_instance

instance : IsNoetherian M.closure := M.closureMap.isNoetherian_of_field

/-- The structural morphism of its strong resolution. -/
abbrev toBase := M.sequence.composite ≫ M.closureMap

instance : Smooth M.toBase := M.smooth

instance : IsProjective M.sequence.composite := M.sequence.isProjective_composite

instance : IsProper M.toBase := by
  dsimp only [toBase]
  infer_instance

instance [IsDomain A] : IsIntegral M.sequence.last := by
  have : Nonempty M.sequence.last := (inferInstance : Nonempty (Spec (.of A) : Scheme)).map M.openMap
  exact last_integral M.sequence

/-- Forgetting only the retained projective-closure data gives the smooth
proper compactification used by the horizontal comparison machinery. -/
def compactification [IsDomain A] : AffineCompactification (k := k) A where
  ambient := M.sequence.last
  toBase := M.toBase
  openMap := M.openMap
  integral := inferInstance
  smooth := inferInstance
  proper := inferInstance
  open_immersion := inferInstance
  dominant := inferInstance
  over_base := M.over_base

/-- Resolve the actual boundary of this chosen strong resolution. -/
abbrev resolved [IsDomain A] := M.compactification.resolution

/-- The final SNC model maps back to the original projective closure. -/
def modification [IsDomain A] : M.resolved.sequence.last ⟶ M.closure :=
  M.resolved.sequence.composite ≫ M.sequence.composite

@[reassoc]
theorem modification_over [IsDomain A] : M.modification ≫ M.closureMap = M.resolved.toBase :=
  Category.assoc _ _ _

/-- The composite of the two actual resolutions is projective: it is
the concatenation of their blowup sequences, up to the canonical equality
of their final schemes. -/
theorem modification_projective [IsDomain A] : IsProjective M.modification := by
  let S := M.sequence.concat M.resolved.sequence
  have : IsProjective S.composite := S.isProjective_composite
  have he : M.modification =
      eqToHom (BlowUpSequence.last_concat M.sequence M.resolved.sequence).symm ≫ S.composite := by
    dsimp only [S]
    rw [BlowUpSequence.composite_concat]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  rw [he]
  exact IsProjective.isIso_comp _ _

theorem resolved_open_over [IsDomain A] :
    M.resolved.openMap ≫ M.modification ≫ M.closureMap =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  rw [M.modification_over]
  exact M.compactification.resolution_open_over

/-- The projective modification preserves the whole original affine
open as the complement of the actual simple normal-crossing boundary. -/
theorem resolved_open_complement [IsDomain A] :
    M.resolved.openMap.opensRange = M.resolved.boundary.support.compl :=
  M.resolved.openMap_range

/-- The final smooth proper model has exactly the dimension of the
original smooth affine scheme. -/
theorem resolved_dimension [IsDomain A] (n : ℕ)
    [SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap k A)))] :
    SmoothOfRelativeDimension n M.resolved.toBase :=
  M.compactification.resolution_relative_dimension n

end ClosureResolution

/-- Every smooth integral affine algebra of finite type has a strong
resolution of its actual projective closure that preserves the entire
original affine open. All closure and modification data are constructed. -/
theorem exists_closureResolution (A : Type) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra.Smooth k A] [IsDomain A] :
    Nonempty (ClosureResolution (k := k) A) := by
  obtain ⟨n,φ,hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k) (S := A)).mp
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
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  refine ⟨⟨n,i.image,i.imageι,inferInstance,inferInstance,S,j,hS.smooth,
    inferInstance,inferInstance,?_⟩⟩
  dsimp only [j]
  rw [liftedOpen_over_assoc]
  exact hi

/-- A constructed strong resolution carrying its original projective
closure, with no compactification hypothesis supplied by the caller. -/
def closureResolution (A : Type) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra.Smooth k A] [IsDomain A] :
    ClosureResolution (k := k) A := Classical.choice (exists_closureResolution A)

end
end BinomialPowerSums.BoundaryResolution
