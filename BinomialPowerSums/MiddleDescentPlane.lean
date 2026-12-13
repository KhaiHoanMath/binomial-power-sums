import BinomialPowerSums.MiddleProjectiveEmbedding
import BinomialPowerSums.MiddleConstituent
import BinomialPowerSums.DixonUniversalProperClass

/-! # Projectivity of the Dixon realization

The plane used in the geometric construction is indexed by Option Bool.
Relabel its three coordinates to match the projective-degree predicate.
-/
namespace BinomialPowerSums.DixonElliptic.Affine
open CategoryTheory AlgebraicGeometry ProjectiveModel ProjectivePolynomialChart
open PeriodSubquotient ParameterCotangent RelativePeriodAlgebra
noncomputable section
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
local notation "T" => (RatFunc.X : K)

private def idx : Option (Fin 2) ≃ Fin 1 × Idx :=
  Fintype.equivOfCardEq (by simp [Idx])

def planeImmersion : model T ⟶ projectiveSpace (Option (Fin 2)) K :=
  ReducedCharts.inclusion (closedLocus T) ≫
    ExtensionEmbedding.embed (Module.Basis.singleton (Fin 1) K) idx

theorem planeImmersion_closed : IsClosedImmersion planeImmersion := by
  unfold planeImmersion
  infer_instance

theorem planeImmersion_over :
    planeImmersion ≫ structureMap (Option (Fin 2)) K = toBase T := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) :=
    Spec.map_id _
  rw [planeImmersion,Category.assoc,ExtensionEmbedding.embed_over,h,Category.comp_id]
  rfl

theorem dixon_smooth : Smooth (toBase T) := (smooth_proper T generic_discriminant).1
attribute [local instance] dixon_smooth

theorem dixon_projective : ProjectiveDegree 1 (gaussManinConnection (toBase T) 1) :=
  ⟨model T,toBase T,dixon_smooth,2,planeImmersion,planeImmersion_closed,planeImmersion_over,
    Connection.IsSubquotientOf.refl _⟩

end
end BinomialPowerSums.DixonElliptic.Affine
