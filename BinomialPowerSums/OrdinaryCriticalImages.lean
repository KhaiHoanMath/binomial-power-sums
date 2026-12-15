import BinomialPowerSums.OrdinaryCriticalPoint
import BinomialPowerSums.OrdinaryCriticalSix
import BinomialPowerSums.OrdinaryCriticalSeven
import BinomialPowerSums.OrdinaryCriticalVariation

/-!
# Full differential Galois images for the sixth through ninth powers

For powers six and seven we give explicit differential equations and
check their indicial roots over the integers. The next two images use
the general endpoint argument.
-/

namespace BinomialPowerSums.SeedGalois

open PascalRows PascalRows.Ordinary ComplexSeed FifthComplex
open scoped Differential RatFunc

noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem ordinary_six_equation :
    CriticalEquation (ordinarySeries 6) 6 6 ((64 : ℤ) : ℂ)⁻¹ :=
  critical_at_reciprocal (by decide) (by decide) Six.rows Six.equation
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ordinary_seven_equation :
    CriticalEquation (ordinarySeries 7) 7 8 ((128 : ℤ) : ℂ)⁻¹ :=
  critical_at_reciprocal (by decide) (by decide) Seven.rows Seven.equation
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

local instance ordinaryCriticalCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance ordinaryCriticalDiffL : Differential L := ⟨CompanionJets.laurentD⟩
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance ordinaryCriticalDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_classical_six_to_eight {r : ℕ} (hr : 6 ≤ r) (hs : r ≤ 8) :
    ClassicalImage r (ordinaryFrame r (by omega)) := by
  interval_cases r
  · exact ordinary_classical_of_critical_small (by decide) ordinary_six_equation (by decide)
  · exact ordinary_classical_of_critical_small (by decide) ordinary_seven_equation (by decide)
  · exact (ordinary_image_iff_small 8 (by decide) (by decide)).mpr
      (ordinary_all_variation 8 (by decide))

theorem ordinary_classical_six_to_nine {r : ℕ} (hr : 6 ≤ r) (hs : r ≤ 9) :
    ClassicalImage r (ordinaryFrame r (by omega)) := by
  rcases eq_or_lt_of_le hs with rfl | h
  · exact (ordinary_image_iff_small 9 (by decide) (by decide)).mpr
      (ordinary_all_variation 9 (by decide))
  · exact ordinary_classical_six_to_eight hr (by omega)

end
end BinomialPowerSums.SeedGalois
