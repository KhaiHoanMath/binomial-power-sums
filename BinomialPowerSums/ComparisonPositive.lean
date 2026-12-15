import BinomialPowerSums.ComparisonPositiveConstant
import BinomialPowerSums.ComparisonPositiveFixed
import BinomialPowerSums.ComparisonPositiveModel

/-! # Positive degrees and the geometric obstruction

For a seed of exponent r occurring in degree k+1 on any standard smooth
affine scheme, a single rational functional detects denominators of size
at least p^(r−2) on classes of integral forms of degree O(p). This holds
in every fixed affine embedding for all sufficiently large primes.

The logarithmic comparison supplies an upper bound of p^(k+1) under
the local expansion and finite image hypotheses of
`Logarithmic.HasModels`. The construction of such data in general
remains open. The passage to integral standard smooth charts is
proved in `ComparisonDescent`.
-/

namespace BinomialPowerSums.AffineComparison

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open KaehlerDifferential RelativePeriodAlgebra AffineRegular ParameterCotangent
open PeriodSubquotient VectorSheafScalars FaceStratumCech
open scoped ExteriorAlgebra Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius
open DifferentialBound DifferentialEquation HarmonicPeriods SeedSharp SeedPropagation Filter
open scoped Classical
attribute [local instance] baseAlgebra

attribute [local instance] standard_smooth

variable [Algebra.IsStandardSmooth K A] {r k : ℕ} {u : ℕ → ℚ}
    (hr : 2 ≤ r)
    (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    (hsub : (formalDerivativeConnection (PowerSeries.mk u)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (k+1 : ℕ)))

include hr hu hsub

/-- The obstruction for the actual Laurent derivative module, with
no choice of a minimal operator in the statement. -/
theorem standard_seed_growth : PoleGrowth A k (r-2) := by
  have h : ∃ μ, IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ := by
    rcases Set.mem_insert_iff.mp hu with rfl|h
    · exact ⟨_,ordinary_least r hr⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨_,alternating_least r hr⟩
  obtain ⟨μ,hμ⟩ := h
  obtain ⟨M,⟨hl,hM⟩,_⟩ := existsUnique_monic_of_least hμ
  have hm : M (Fin.last μ) ≠ 0 := hl ▸ one_ne_zero
  apply standard_pole_growth hr hu hμ hM hm
  apply Connection.IsSubquotientOf.trans _ hsub
  let e := minimalOperatorEquiv hμ hM hm
  apply Connection.IsSubquotientOf.of_factor e.toLinearMap LinearMap.id
    (minimalOperatorEquiv_horizontal hμ hM hm) (fun _ => rfl) _ Function.surjective_id
  rw [LinearMap.ker_eq_bot.mpr e.injective]
  exact bot_le

theorem standard_seed_coordinates {t : Finset A} (ht : Algebra.adjoin K (t : Set A) = ⊤) :
    CoordinateGrowth t k (r-2) :=
  (standard_seed_growth hr hu hsub).coordinates ht

/-- Either one fixed affine embedding with the indicated upper bound,
or a logarithmic comparison with integral charts, suffices. -/
theorem standard_seed_degree (h : Logarithmic.HasModels A k ∨
    ∃ t : Finset A, Algebra.adjoin K (t : Set A) = ⊤ ∧ CoordinateBound t k) :
    r-2 ≤ k+1 := by
  apply (standard_seed_growth hr hu hsub).le
  rcases h with h|⟨t,ht,h⟩
  · exact h.pole_bound
  · exact h.pole_bound ht

end
end BinomialPowerSums.AffineComparison
