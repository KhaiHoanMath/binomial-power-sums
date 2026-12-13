import BoundaryStrata.TorusProjectiveDegree
import BinomialPowerSums.QuarticSimple

/-! # Actual projective middle-degree realization of the ordinary quartic

The constructed rank-three quartic module is simple over `ℚ(z)` and has its
actual seed-period realization. The torus compactification therefore gives
an unconditional smooth projective middle-degree realization in degree one
or two. Exclusion of degree one is not asserted.
-/

namespace BinomialPowerSums.QuarticProjectiveDegree

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra QuarticFrobenius ParameterCotangent
open AlgebraicGeometry CategoryTheory ProjectiveEmbedding ProjectivePolynomialChart
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

/-- The actual ordinary quartic module has a smooth projective
middle-degree realization of relative dimension one or two. -/
theorem quartic_middle_projective_degree_one_to_two :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ∧
      ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p)
        (n : ℕ) (i : Y ⟶ projectiveSpace (Option (Fin n)) K),
        IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) K = p ∧
          SmoothOfRelativeDimension m p ∧
            connection.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hscalar := TorusAmbientCohomology.not_scalar_of_finrank connection (by
    rw [module_finrank]
    decide)
  obtain ⟨m,hm,Y,p,hs,hp,hdim,hf⟩ :=
    TorusProjectiveDegree.ordinary_middle_projective_degree_le connection quartic_simple
      hscalar 2 seed_constituent
  have : IsProjective p := hp
  have hd : SmoothDegree m connection := ⟨Y,p,hs,inferInstance,inferInstance,hf⟩
  have hpos := MiddleDescent.positive_degree (r := 4) (by decide)
    (u := QuarticJet.primary) (by simp [QuarticJet.primary]) QuarticJet.least_rational
    QuarticJet.Frobenius.rationalOperator_annihilates
    QuarticJet.Frobenius.rationalOperator_leading_ne_zero hd
  obtain ⟨n,i,hi,hover⟩ := projective_affine_embedding p
  exact ⟨m,hpos,hm,Y,p,hs,n,i,hi,hover,hdim,hf⟩

/-- The unconditional quartic upper bound in the main projective-degree interface. -/
theorem quartic_projective_degree_one_to_two :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ∧ ProjectiveDegree m connection := by
  obtain ⟨m,hm,hm2,Y,p,hs,n,i,hi,hover,_,hf⟩ :=
    quartic_middle_projective_degree_one_to_two
  exact ⟨m,hm,hm2,Y,p,hs,n,i,hi,hover,hf⟩

end
end BinomialPowerSums.QuarticProjectiveDegree
