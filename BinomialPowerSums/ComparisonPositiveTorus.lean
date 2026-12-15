import BinomialPowerSums.ComparisonPositivePole
import BinomialPowerSums.ComparisonPositiveFaces
import BinomialPowerSums.TorusSeedCohomology

/-! # Actual denominator lower bounds on the two seed complements

Specializing to the ordinary and alternating affine models gives a
lower bound of p^n in degree n+1 for exponent n+2. It is a bound on
the cohomology classes of integral forms of degree O(p), without any
assumption about the reductions of those schemes.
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

open RelativeTopDeRham FaceStratumDeRham TorusSeedCohomology

theorem face_pole_growth {t c r μ k : ℕ}
    (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
    [Smooth (structureMap (FaceRing B E))] {u : ℕ → ℚ} (hr : 2 ≤ r)
    (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
    (hsub : (formalDerivativeConnection (PowerSeries.mk u)).IsSubquotientOf
      (gaussManinConnection (structureMap (FaceRing B E)) (k+1 : ℕ))) :
    PoleGrowth (FaceRing B E) k (r-2) := by
  obtain ⟨M,⟨hl,hM⟩,_⟩ := existsUnique_monic_of_least hμ
  have hm : M (Fin.last μ) ≠ 0 := hl ▸ one_ne_zero
  apply seed_pole_growth _ (faceDerivative_base B E) hr hu hμ hM hm ((face_localization B E).growthLift _ _)
  apply Connection.IsSubquotientOf.trans _ hsub
  let e := minimalOperatorEquiv hμ hM hm
  apply Connection.IsSubquotientOf.of_factor e.toLinearMap LinearMap.id
    (minimalOperatorEquiv_horizontal hμ hM hm) (fun _ => rfl) _ Function.surjective_id
  rw [LinearMap.ker_eq_bot.mpr e.injective]
  exact bot_le

/-- The ordinary polar complement in its original parameter. -/
theorem ordinary_pole_growth (n : ℕ) : PoleGrowth (OrdinaryRing (n+1)) n n := by
  have hr : 2 ≤ n+2 := by omega
  let : Smooth (structureMap (OrdinaryRing (n+1))) := ordinaryMap_smooth (n+1)
  exact face_pole_growth (ordinaryPole (n+1)) ∅ hr (Set.mem_insert _ _)
    (ordinary_least (n+2) hr)
    (ordinary_simple_constituent n (ordinary_simple (n+2) hr) (Connection.IsSubquotientOf.refl _))

/-- The alternating polar complement before any quadratic substitution. -/
theorem alternating_pole_growth (n : ℕ) : PoleGrowth (AlternatingRing (n+1)) n n := by
  have hr : 2 ≤ n+2 := by omega
  let : Smooth (structureMap (AlternatingRing (n+1))) := alternatingMap_smooth (n+1)
  exact face_pole_growth (alternatingPole (n+1)) ∅ hr
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    (alternating_least (n+2) hr)
    (alternating_simple_constituent n (alternating_simple (n+2) hr)
      (Connection.IsSubquotientOf.refl _))

end
end BinomialPowerSums.AffineComparison
