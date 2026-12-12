import BinomialPowerSums.DivisorialChartComparison
import BinomialPowerSums.DivisorialAdaptedBasis

/-! # Global logarithmic comparison for a scheme with adapted coordinates

Let U be open in X over a field of characteristic zero. On a cover by
affine étale coordinate charts, suppose that the complement is cut out
by a product of distinct coordinate directions, each with a regular
prime or invertible equation. The canonical inclusion of the intrinsic
logarithmic complex then computes the ordinary direct image of the
de Rham complex of the complement in all degrees.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (p : X ⟶ Spec (.of K)) (U : Opens X)
variable (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V))
include h

/-- Quasi-isomorphism on X, obtained by evaluating on a basis of
adapted affine opens and applying exact sheafification. -/
theorem logarithmicInclusion_quasiIso : QuasiIso (logarithmicInclusion p U) :=
  logarithmicInclusion_quasiIso_of_basis p U _ (adapted_isBasis p U h)
    fun i => (Classical.choice i.property).localInclusion_quasiIso

/-- The canonical inclusion into the ordinary direct image, in all degrees. -/
theorem fullToPunctured_quasiIso : QuasiIso (fullToPunctured p U) :=
  fullToPunctured_quasiIso_of_basis p U _ (adapted_isBasis p U h)
    fun i => (Classical.choice i.property).localInclusion_quasiIso

end
end BinomialPowerSums.DivisorialLog
