import BinomialPowerSums.TorusBlockCohomology
import BinomialPowerSums.TorusSignedSeedPeriod
import BinomialPowerSums.SimpleConstituentSerre

/-! # Intrinsic top-degree cohomology for both actual seed periods

The actual one-block period quotients and the vanishing of all positive
face columns place both formal seed connections in the Serre class of
the single intrinsic Gauss--Manin group in degree `r-1`. There is no
polynomial correction and no contribution from lower face degrees.
-/

namespace BinomialPowerSums.TorusSeedCohomology
open AlgebraicGeometry CategoryTheory RelativeTopDeRham FaceStratumDeRham
open PeriodSubquotient ParameterCotangent RelativePeriodAlgebra HarmonicPeriods
open HarmonicPeriods.SignedBlockCoordinates TorusSeedPeriod
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "K" => RatFunc ℚ
local notation "e₀" => (0 : (Bool × ℕ) →₀ ℕ)
attribute [local instance] HasDerivedCategory.standard rationalParameter smooth_faceStructure

abbrev ordinaryPole (d : ℕ) := clearedPole d e₀ (ordinaryDenominator e₀)
abbrev alternatingPole (d : ℕ) := clearedPole d e₀ (alternatingDenominator e₀)
abbrev OrdinaryRing (d : ℕ) := FaceRing (ordinaryPole d) ∅
abbrev AlternatingRing (d : ℕ) := FaceRing (alternatingPole d) ∅

/-- The actual structure map of the ordinary period's affine scheme. -/
def ordinaryMap (d : ℕ) : Spec (.of (OrdinaryRing d)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (OrdinaryRing d)))

/-- The actual structure map of the alternating period's affine scheme. -/
def alternatingMap (d : ℕ) : Spec (.of (AlternatingRing d)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlternatingRing d)))

instance ordinaryMap_smooth (d : ℕ) : Smooth (ordinaryMap d) := smooth_faceStructure _ _
instance alternatingMap_smooth (d : ℕ) : Smooth (alternatingMap d) := smooth_faceStructure _ _

/-- The actual ordinary seed is controlled by degree `r-1` on its single
affine polar complement, with the intrinsic Katz--Oda connection. -/
theorem ordinary_reduction (n : ℕ) {P : DifferentialProperty.{0,0} K}
    (hP : SerreClosed P)
    (h : P (gaussManinConnection (ordinaryMap (n+1)) ((n+1:ℕ):ℤ))) :
    P (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ)))) := by
  let D := rationalConnection (ordinaryPole (n+1))
  let v := signedTopClass (n+1) e₀ (1 : BlockPolynomial e₀) (ordinaryDenominator e₀)
  have hD : P D := TorusBlockCohomology.top_mem (ordinaryPole (n+1)) empty_cube_card
    n (by simp) hP h
  obtain ⟨L,hL,_,hh⟩ := ordinary_laurent_quotient (n+1)
  exact hP.of_horizontal_surjective (D.restrictCyclic v) _ L hh hL
    (hP.sub D (D.cyclic v) (fun _ hx => D.cyclic_stable v hx) hD)

/-- The alternating seed uses its original parameter and the same exact
top cohomological degree on the literal signed period presentation. -/
theorem alternating_reduction (n : ℕ) {P : DifferentialProperty.{0,0} K}
    (hP : SerreClosed P)
    (h : P (gaussManinConnection (alternatingMap (n+1)) ((n+1:ℕ):ℤ))) :
    P (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ)))) := by
  let D := rationalConnection (alternatingPole (n+1))
  let v := signedTopClass (n+1) e₀ (1 : BlockPolynomial e₀) (alternatingDenominator e₀)
  have hD : P D := TorusBlockCohomology.top_mem (alternatingPole (n+1)) empty_cube_card
    n (by simp) hP h
  obtain ⟨L,hL,_,hh⟩ := alternating_laurent_quotient (n+1)
  exact hP.of_horizontal_surjective (D.restrictCyclic v) _ L hh hL
    (hP.sub D (D.cyclic v) (fun _ hx => D.cyclic_stable v hx) hD)

/-- Every simple constituent of the ordinary seed occurs in the actual
intrinsic top-degree de Rham connection of the single polar complement. -/
theorem ordinary_simple_constituent (n : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    {G : Connection K V} (hG : G.Simple)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    G.IsSubquotientOf (gaussManinConnection (ordinaryMap (n+1)) ((n+1:ℕ):ℤ)) := by
  by_contra hn
  exact ordinary_reduction n hG.exclusion_serreClosed hn hseed

/-- The corresponding constituent statement for the alternating seed. -/
theorem alternating_simple_constituent (n : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    {G : Connection K V} (hG : G.Simple)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    G.IsSubquotientOf (gaussManinConnection (alternatingMap (n+1)) ((n+1:ℕ):ℤ)) := by
  by_contra hn
  exact alternating_reduction n hG.exclusion_serreClosed hn hseed

end
end BinomialPowerSums.TorusSeedCohomology
