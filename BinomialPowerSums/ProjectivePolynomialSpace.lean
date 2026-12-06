import BinomialPowerSums.ProjectivePolynomialChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # A smooth proper ambient space for affine principal opens

We use the standard grading on a polynomial ring. The opens where one
coordinate is nonzero cover its projective spectrum. Their affine coordinates
also identify its structure morphism with a smooth morphism over the given
base ring.
-/

namespace BinomialPowerSums.ProjectivePolynomialChart

open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

universe u
variable (σ k : Type u) [CommRing k]

/-- The degree-zero part of the homogeneous coordinate ring consists of the
scalars. -/
def scalarEquiv : k ≃+* Grading σ k 0 :=
  RingEquiv.ofBijective (algebraMap k _) ⟨fun a b e ↦
    MvPolynomial.C_injective σ k (congrArg Subtype.val e), fun p ↦ by
    refine ⟨p.val.coeff 0, Subtype.ext ?_⟩
    change C _ = p.val
    exact (totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous σ).mpr p.property)).symm⟩

/-- The projective spectrum of the graded polynomial ring. -/
abbrev projectiveSpace := Proj (Grading σ k)

/-- The structural map to the coefficient ring. -/
def structureMap : projectiveSpace σ k ⟶ Spec (.of k) :=
  Proj.toSpecZero (Grading σ k) ≫ Spec.map (scalarEquiv σ k).toCommRingCatIso.hom

local instance scalarTower : IsScalarTower k (Grading σ k 0) (MvPolynomial σ k) :=
  IsScalarTower.of_algebraMap_eq (R := k) (S := Grading σ k 0)
    (A := MvPolynomial σ k) fun _ ↦ rfl

instance [Finite σ] : IsProper (structureMap σ k) := by
  let : Algebra.FiniteType (Grading σ k 0) (MvPolynomial σ k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  unfold structureMap
  infer_instance

/-- Insert the affine coordinate ratios as the chart where the pivot is nonzero. -/
def chartInclusion (i : σ) : Spec (.of (Coords k i)) ⟶ projectiveSpace σ k :=
  Spec.map (chartEquiv k i).toCommRingCatIso.hom ≫
    Proj.awayι (Grading σ k) (X i) (isHomogeneous_X k i) one_pos

instance (i : σ) : IsOpenImmersion (chartInclusion σ k i) := by
  unfold chartInclusion
  exact IsOpenImmersion.comp _ _

theorem structureOnChart (i : σ) :
    chartInclusion σ k i ≫ structureMap σ k =
      Spec.map (CommRingCat.ofHom (algebraMap k (Coords k i))) := by
  simp only [chartInclusion, structureMap, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (chartEquiv_constants (k := k) i)

/-- The nonvanishing loci of the individual coordinates cover projective space. -/
theorem iSup_coordinateOpens :
    ⨆ i : σ, Proj.basicOpen (Grading σ k) (X i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, isHomogeneous_X k i⟩)
  rw [← Algebra.adjoin_adjoin_of_tower k (S := Grading σ k 0), MvPolynomial.adjoin_range_X]
  simp

instance [Finite σ] : Smooth (structureMap σ k) := by
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth.{u}) _ (iSup_coordinateOpens σ k)]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth.{u})
    (Proj.basicOpenIsoSpec _ _ (isHomogeneous_X k i) one_pos).inv, ← Category.assoc,
    ← Proj.awayι, ← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth.{u})
      (Spec.map (chartEquiv k i).toCommRingCatIso.hom), ← Category.assoc]
  change Smooth (chartInclusion σ k i ≫ structureMap σ k)
  rw [structureOnChart, HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
  exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth k (Coords k i) from {})

/-- The zero homogeneous prime is a generic point when the base is a domain. -/
instance [IsDomain k] [Nonempty σ] : IrreducibleSpace (projectiveSpace σ k) := by
  let G := homogeneousSubmodule σ k
  let η : ProjectiveSpectrum G := ⟨⊥, Ideal.isPrime_bot, by
    intro h
    obtain ⟨i⟩ := ‹Nonempty σ›
    have hi : (X i : MvPolynomial σ k) ∈ HomogeneousIdeal.irrelevant G :=
      HomogeneousIdeal.mem_irrelevant_of_mem G one_pos (isHomogeneous_X k i)
    exact MvPolynomial.X_ne_zero i (h hi)⟩
  change IrreducibleSpace (ProjectiveSpectrum G)
  apply (irreducibleSpace_def _).mpr
  have hη : IsGenericPoint η Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (ProjectiveSpectrum.le_iff_mem_closure G η x).mp
      (show η.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  exact hη.isIrreducible

end
end BinomialPowerSums.ProjectivePolynomialChart
