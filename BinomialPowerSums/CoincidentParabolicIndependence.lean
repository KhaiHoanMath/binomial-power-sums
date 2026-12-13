import BinomialPowerSums.CoincidentParabolicCoordinates
import BinomialPowerSums.FullPrimeSeedRing
import BinomialPowerSums.FullPrimeParabolic

/-! # Independence of three actual parabolic companion coordinates -/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open PowerSeries PrimeJet FullPrimeBlocks CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem parabolic_coordinates_independent :
    AlgebraicIndependent (field seeds)
      ![(liftQ x : LaurentSeries ℂ),(liftQ y₀ : LaurentSeries ℂ),
        (liftQ y₁ : LaurentSeries ℂ)] := by
  let b : Fin 2 → ℚ⟦X⟧ := ![B5,B6]
  let y : Fin 2 → ℚ⟦X⟧ := ![y₀,y₁]
  have hb : AlgebraicIndependent seedCoefficientRing (fun i ↦ liftQ (b i)) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    convert independent_over_seed_ring harmonic_pair_independent using 1
    funext i
    fin_cases i <;> rfl
  have hy (i : Fin 2) : First (y i) (b i) := by
    fin_cases i
    · exact y₀_first
    · exact y₁_first
  have hb₀ (i : Fin 2) : First (b i) 0 := by
    fin_cases i
    · exact B5_first
    · exact B6_first
  have h := parabolic_independent seedCoefficientRing seedCoefficientRing_le
    x a y b x_first a_first hy hb₀ hb
  have hL := h.map' (f := IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  have hK := independent_over_seed_field hL
  have hfin := hK.comp (finSuccEquiv 2) (finSuccEquiv 2).injective
  convert hfin using 1
  funext i
  fin_cases i <;> rfl

end
end BinomialPowerSums.Coincident.HarmonicDigits
