import BoundaryStrata.ProjectiveDescent
import BinomialPowerSums.KatzProjectiveCurvature
import BinomialPowerSums.MinimalDifferentialModule
import BinomialPowerSums.SeedSharpOrders

/-!
# Proposition 11.3 on the two resolved hypersurfaces

The projective curvature theorem excludes every lower degree by descent.
Apply the same exclusion to the open strata of the boundary of each
specific compactification. This forces the simple constituent to occur
on the compactification itself. We retain the original field ℚ(z),
including for the normalized alternating seed.
-/

namespace BinomialPowerSums.TorusProjectiveDegree

open PeriodSubquotient DifferentialBound HarmonicPeriods DifferentialEquation
open RelativePeriodAlgebra ParameterCotangent Filter Companions
open AlgebraicGeometry CategoryTheory ProjectiveEmbedding ProjectivePolynomialChart
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

/-- For any minimal operator of either seed, the smooth and projective
least degrees are both r−2. -/
theorem seed_least_degrees {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) ∧
    IsLeast {j | ProjectiveDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) := by
  obtain ⟨hp,hs⟩ := AffineComparison.seed_sharp_of_projective_curvature hr hu hμ hM hl
    (AffineComparison.projective_curvature_below _)
  exact ⟨hs,hp,fun _ h => hs.2 (ProjectiveDegree.smooth h)⟩

section ActualCompactifications

open BoundaryResolution TorusHypersurface TorusProperDegree
attribute [local instance] ordinary_smooth alternating_smooth
set_option maxRecDepth 8000
set_option maxHeartbeats 1700000

/-- Middle cohomology of the resolved ordinary hypersurface, with
the sharp lower bound among all smooth varieties. -/
theorem ordinary_sharp_on_resolution {n : ℕ}
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (SeedSharp.primary (n+2))} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (SeedSharp.primary (n+2)))
    (hl : M (Fin.last μ) ≠ 0) :
    IsProjective (ordinaryClosureResolution n).resolved.toBase ∧
    SmoothOfRelativeDimension n (ordinaryClosureResolution n).resolved.toBase ∧
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (@gaussManinConnection _ (ordinaryClosureResolution n).resolved.toBase
        (ordinaryClosureResolution n).resolved.smooth (n : ℤ)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))} n := by
  have hG := SeedPropagation.minimal_operator_simple hμ
    (SeedPropagation.ordinary_simple (n+2) (by omega)) hM hl
  have hleast : IsLeast {j | SmoothDegree j
      (scalarOperatorConnection (differentialCoefficients M))} n :=
    (seed_least_degrees (r := n+2) (by omega)
      (u := fun k => (ordinary (n+2) k : ℚ)) (Set.mem_insert _ _) hμ hM hl).1
  refine ⟨(ordinaryClosureResolution n).resolved_projective,
    ordinary_modification_dimension n, ?_, hleast⟩
  exact (ordinaryClosureResolution n).resolved.simple_affine_in_ambient_of_minimal
    (OrdinaryRing (n+1)) (ordinaryClosureResolution n).over_base n hG
    (ordinary_minimal_affine (n := n) hμ hM hl) (fun _ hj h => hj.not_ge (hleast.2 h))

/-- Middle cohomology of the resolved alternating hypersurface, with
the sharp lower bound among all smooth varieties. -/
theorem alternating_sharp_on_resolution {n : ℕ}
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (SeedSharp.signedPrimary (n+2))} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (SeedSharp.signedPrimary (n+2)))
    (hl : M (Fin.last μ) ≠ 0) :
    IsProjective (alternatingClosureResolution n).resolved.toBase ∧
    SmoothOfRelativeDimension n (alternatingClosureResolution n).resolved.toBase ∧
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (@gaussManinConnection _ (alternatingClosureResolution n).resolved.toBase
        (alternatingClosureResolution n).resolved.smooth (n : ℤ)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))} n := by
  have hG := SeedPropagation.minimal_operator_simple hμ
    (SeedPropagation.alternating_simple (n+2) (by omega)) hM hl
  have hleast : IsLeast {j | SmoothDegree j
      (scalarOperatorConnection (differentialCoefficients M))} n :=
    (seed_least_degrees (r := n+2) (by omega)
      (u := fun k => (alternating (n+2) k : ℚ)) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hμ hM hl).1
  refine ⟨(alternatingClosureResolution n).resolved_projective,
    alternating_modification_dimension n, ?_, hleast⟩
  exact (alternatingClosureResolution n).resolved.simple_affine_in_ambient_of_minimal
    (AlternatingRing (n+1)) (alternatingClosureResolution n).over_base n hG
    (alternating_minimal_affine (n := n) hμ hM hl) (fun _ hj h => hj.not_ge (hleast.2 h))

/-- Proposition 11.3 for the ordinary seed of exponent n+2.
The operator is the unique monic equation of its least order. -/
theorem ordinary_middle (n : ℕ) :
    ∃! M : Fin (((n+2+1)^2/8)+1) → K,
      M (Fin.last ((n+2+1)^2/8)) = 1 ∧
      RationalOperatorAnnihilates M (SeedSharp.primary (n+2)) ∧
      IsProjective (ordinaryClosureResolution n).resolved.toBase ∧
      SmoothOfRelativeDimension n (ordinaryClosureResolution n).resolved.toBase ∧
      (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
        (@gaussManinConnection _ (ordinaryClosureResolution n).resolved.toBase
          (ordinaryClosureResolution n).resolved.smooth (n : ℤ)) ∧
      IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))} n := by
  have hμ := SeedSharp.ordinary_least (n+2) (by omega)
  obtain ⟨M,⟨hl,hM⟩,hu⟩ := existsUnique_monic_of_least hμ
  refine ⟨M,⟨hl,hM,ordinary_sharp_on_resolution (n := n) hμ hM (by rw [hl]; exact one_ne_zero)⟩,?_⟩
  exact fun N hN => hu N ⟨hN.1,hN.2.1⟩

/-- Proposition 11.3 for the alternating seed of exponent n+2.
The operator is the unique monic equation of its least order. -/
theorem alternating_middle (n : ℕ) :
    ∃! M : Fin (((n+2)^2/4)+1) → K,
      M (Fin.last ((n+2)^2/4)) = 1 ∧
      RationalOperatorAnnihilates M (SeedSharp.signedPrimary (n+2)) ∧
      IsProjective (alternatingClosureResolution n).resolved.toBase ∧
      SmoothOfRelativeDimension n (alternatingClosureResolution n).resolved.toBase ∧
      (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
        (@gaussManinConnection _ (alternatingClosureResolution n).resolved.toBase
          (alternatingClosureResolution n).resolved.smooth (n : ℤ)) ∧
      IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))} n := by
  have hμ := SeedSharp.alternating_least (n+2) (by omega)
  obtain ⟨M,⟨hl,hM⟩,hu⟩ := existsUnique_monic_of_least hμ
  refine ⟨M,⟨hl,hM,alternating_sharp_on_resolution (n := n) hμ hM (by rw [hl]; exact one_ne_zero)⟩,?_⟩
  exact fun N hN => hu N ⟨hN.1,hN.2.1⟩

end ActualCompactifications

end
end BinomialPowerSums.TorusProjectiveDegree
