import BinomialPowerSums.KatzProjectiveCycles
import BinomialPowerSums.KatzIntegralRelativeSpread
import BinomialPowerSums.KatzTwistSmooth
import BinomialPowerSums.ComparisonProjective

/-!
# The projective curvature estimate

For a smooth closed subscheme of projective space over ℚ(z), the Euler
curvature in degree j satisfies the arithmetic bound of exponent j+1.
The proof works with an integral Čech representative of each class,
without requiring any choice of a free basis after reduction.
-/

namespace BinomialPowerSums

open CategoryTheory AlgebraicGeometry ProjectivePolynomialChart UniversalExterior
open ParameterCotangent RelativePeriodAlgebra DivisorialLog Filter
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient
open Katz KatzAbsolute KatzOrder
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 450
local notation "K" => RatFunc ℚ

namespace KatzProjective

variable {σ : Type} [Fintype σ] [LinearOrder σ] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of K)) [Smooth p]
    (e : Y ⟶ projectiveSpace σ K) [IsClosedImmersion e]
    (he : e ≫ ProjectivePolynomialChart.structureMap σ K = p)
    (j : ℕ)

include he

/-- Integral data for a prescribed cohomology class, simultaneously
at every prime, over a single finite type differential order. -/
theorem realized (v : hypercohomology (sheafDeRhamComplex p) (j:ℤ)) :
    Realized σ (gaussManinConnection p j) j v := by
  have : IsProper p := by rw [← he]; infer_instance
  obtain ⟨x,hx,rfl⟩ := value_of_cycle p (cover e) j (iSup_cover e) (affine_cells e) v
  apply (topAtlas p e he).realized (lifts p e he) (smooth p e he) (torsion_free p e he)
  filter_upwards [eventually_toRow p e he j x] with s hs
  obtain ⟨y,rfl⟩ := hs
  exact ⟨y,fun O hO => represents p e he s j (lifts p e he) O hO y hx⟩

/-- Before taking Laurent coefficients, a fixed finite module contains
the divided curvature iterates for all primes. -/
theorem integral (v : hypercohomology (sheafDeRhamComplex p) (j:ℤ)) :
    ∃ s : Finset K, ∃ M : Submodule (orderRing s) (hypercohomology (sheafDeRhamComplex p) (j:ℤ)),
      M.FG ∧ ∀ l : ℕ, l.Prime → ∃ w ∈ M,
        (psi (gaussManinConnection p j) l)^[j+1] v = l • w :=
  (realized p e he j v).integral

/-- The Euler curvature bound on the actual projective Gauss–Manin connection. -/
theorem curvature : CurvatureBound (gaussManinConnection p j) (j+1) :=
  Realized.bound (realized p e he j)

end KatzProjective

/-- The positive-degree input to the projective descent theorem is unconditional. -/
theorem AffineComparison.projective_curvature_below (q : ℕ) :
    AffineComparison.ProjectiveCurvatureBelow q := by
  intro j _ _ Y p _ n e h he
  let b := Fintype.equivFin (Option (Fin n))
  let : LinearOrder (Option (Fin n)) := LinearOrder.lift' b b.injective
  exact KatzProjective.curvature p e he j

end
end BinomialPowerSums
