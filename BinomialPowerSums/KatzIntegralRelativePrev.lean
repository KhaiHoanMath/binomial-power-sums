import BinomialPowerSums.KatzIntegralRelativeDiff
import BinomialPowerSums.KatzCycleComparison

/-!
# Boundaries in the integral Čech complex

The preceding differential is reindexed in order to include degree
zero. Its image is an actual boundary in the complex of sections.
Injectivity of the comparison then gives the integral square-zero law.
-/

namespace BinomialPowerSums.KatzProjective
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ProjectivePolynomialChart KatzAbsolute KatzCech Katz
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra

attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

local notation "K" => RatFunc ℚ
variable {σ : Type} [Fintype σ] [LinearOrder σ]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K)
    [IsClosedImmersion e] (he : e ≫ structureMap σ K = p)

variable (s : Finset K) (j : ℕ)
variable (L : ∀ t : Finset σ, t.Nonempty → KaehlerLie.Lift K ((topAtlas p e he).A t))
  (O : Operators ((topAtlas p e he).presheaf s)) (hO : (topAtlas p e he).Formulas L s O)

include hO

theorem toRow_diff_eq {m k : ℤ} (h : m+1 = k)
    (x : Term ((topAtlas p e he).presheaf s) m) :
    toRow p e he s k (Operators.align h (O.diff m x)) =
      (cochains p (cover e)).d m k (toRow p e he s m x) := by
  subst k
  exact (toRow_diff p e he s m L O hO x).trans
    (global_d (cover e) m (sequence p).X₃ (toRow p e he s m x)).symm

theorem toRow_prev (x : Term ((topAtlas p e he).presheaf s) ((j:ℤ)-1)) :
    toRow p e he s j (O.prev j x) =
      (cochains p (cover e)).d ((j:ℤ)-1) j (toRow p e he s ((j:ℤ)-1) x) :=
  toRow_diff_eq p e he s L O hO (sub_add_cancel (j:ℤ) 1) x

theorem diff_prev_zero (x : Term ((topAtlas p e he).presheaf s) ((j:ℤ)-1)) :
    O.diff j (O.prev j x) = 0 := by
  apply toRow_injective p e he s ((j:ℤ)+1)
  rw [map_zero,toRow_diff p e he s j L O hO,toRow_prev p e he s j L O hO]
  refine Eq.trans (global_d (cover e) j (sequence p).X₃ _).symm ?_
  exact ConcreteCategory.congr_hom
    ((cochains p (cover e)).d_comp_d ((j:ℤ)-1) j ((j:ℤ)+1)) (toRow p e he s ((j:ℤ)-1) x)

end
end BinomialPowerSums.KatzProjective
