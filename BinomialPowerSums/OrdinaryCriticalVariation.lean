import BinomialPowerSums.OrdinaryCriticalEndpoint

/-!
# Rank-one variation of both seed systems in all degrees

At the right endpoint the Laurent system cannot split, whereas an
independent family of Taylor solutions has codimension at most one.
Thus a differential automorphism moves precisely one direction.
-/

namespace BinomialPowerSums.SeedGalois

open PascalRows Spectra ComplexSeed FifthComplex SeedJordan
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 4000

local instance ocVariationDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local instance ocVariationCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance ocVariationDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_all_variation (r : ℕ) (hr : 3 ≤ r) :
    RankOneVariation (ordinaryFrame r (by omega)).image := by
  have hn : 0 < (r+1)^2/8 := Nat.div_pos (by nlinarith) (by decide)
  exact Frame.variation_of_place (ordinaryFrame r (by omega)) (ordinary_least r (by omega))
    rfl hn _ (ordinary_simple_equation r (by omega) ((2:ℂ)^r)⁻¹ (by simp))
      (ordinary_nonsplit r hr _ rfl)

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_all_variation (r : ℕ) (hr : 3 ≤ r) :
    RankOneVariation (alternatingFrame r (by omega)).image := by
  have hn : 0 < r^2/4 := Nat.div_pos (by nlinarith) (by decide)
  have hp : 0 < alternatingValue r 0 := alternatingValue_pos r ⟨0,by omega⟩
  exact Frame.variation_of_place (alternatingFrame r (by omega)) (alternating_least r (by omega))
    rfl hn _ (alternating_simple_equation r (by omega) (alternatingValue r 0:ℂ)⁻¹
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')))
    (alternating_nonsplit r hr _ rfl)

end Alternating

end
end BinomialPowerSums.SeedGalois
