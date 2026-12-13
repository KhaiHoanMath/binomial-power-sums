import BinomialPowerSums.MiddleProjectiveQuadratic
import BinomialPowerSums.MiddleProjectiveDense
import BinomialPowerSums.MiddleProjectiveEmbedding
import BinomialPowerSums.DixonProperPeriod

/-! # A smooth projective compactification of the signed cubic torus

The hypersurface over K = ℚ(z) is the spectrum of the two-unit Laurent
presentation with its single signed equation. Its quadratic constant
field is retained. The compactification is the Dixon plane cubic over
that field viewed as a K-scheme. It embeds in projective five-space
over K, and the given torus is a dense open subscheme.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus

open AlgebraicGeometry CategoryTheory ProjectiveModel ProjectivePolynomialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

abbrev V := Spec (.of Hypersurface)
abbrev completion := model t

def torusStructureMap : V ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K Hypersurface))

def baseChange : Spec (.of L) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

def structuralMap : completion ⟶ Spec (.of K) := toBase t ≫ baseChange

private def toBranch : V ⟶ Spec (.of Branch) :=
  Spec.map identify.symm.toRingEquiv.toCommRingCatIso.hom

private instance : IsIso toBranch := by unfold toBranch; infer_instance

def openMap : V ⟶ completion := toBranch ≫ inclusion d t branch_relation

theorem openMap_over : openMap ≫ structuralMap = torusStructureMap := by
  rw [openMap, structuralMap, Category.assoc, ← Category.assoc (inclusion d t branch_relation),
    inclusion_over, toBranch, baseChange, torusStructureMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact identify.symm.commutes a

theorem openMap_open : IsOpenImmersion openMap := by
  have := inclusion_open d t branch_relation (by norm_num)
  unfold openMap
  infer_instance

theorem openMap_dense : IsDominant openMap := by
  have := inclusion_dense d t branch_relation
  unfold openMap
  infer_instance

theorem discriminant_ne : t^3 * (1 - 27*t) ≠ 0 := by
  have h := (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr
    Affine.generic_discriminant
  simpa only [map_mul, map_sub, map_pow, map_one, map_ofNat] using h

theorem structural_smooth : Smooth structuralMap := by
  have h : Algebra.Etale K L :=
    ⟨Algebra.FormallyEtale.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have he : (algebraMap K L).Etale := RingHom.etale_algebraMap.mpr h
  have hb : Etale baseChange := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr he
  have hc := (smooth_proper t discriminant_ne).1
  unfold structuralMap
  infer_instance

abbrev space := projectiveSpace (Option (Fin 5)) K

private def basis := Module.finBasisOfFinrankEq K L extension_degree

private def index : Option (Fin 5) ≃ Fin 2 × Idx :=
  Fintype.equivOfCardEq (by simp [Idx])

/-- The two sets of three homogeneous coordinates are the plane coordinates
multiplied by the two basis elements of L/K. -/
def closedMap : completion ⟶ space :=
  ReducedCharts.inclusion (closedLocus t) ≫ ExtensionEmbedding.embed basis index

theorem closedMap_closed : IsClosedImmersion closedMap := by
  unfold closedMap
  infer_instance

theorem closedMap_over :
    closedMap ≫ structureMap (Option (Fin 5)) K = structuralMap := by
  rw [closedMap, Category.assoc, ExtensionEmbedding.embed_over]
  exact (Category.assoc _ _ _).symm

theorem structural_proper : IsProper structuralMap := by
  have := closedMap_closed
  rw [← closedMap_over]
  infer_instance

/-- The geometric compactification in Proposition 11.3 for the signed cubes. -/
theorem signed_cubic_compactification :
    IsOpenImmersion openMap ∧ IsDominant openMap ∧ openMap ≫ structuralMap = torusStructureMap ∧
    Smooth structuralMap ∧ IsProper structuralMap ∧ IsClosedImmersion closedMap ∧
    closedMap ≫ structureMap (Option (Fin 5)) K = structuralMap :=
  ⟨openMap_open, openMap_dense, openMap_over, structural_smooth, structural_proper,
    closedMap_closed, closedMap_over⟩

end
end BinomialPowerSums.DixonElliptic.SignedTorus
