import BinomialPowerSums.SignedCriticalAll
import BinomialPowerSums.SignedCriticalImages

/-! # Specializations for alternating derivative bases

The first ranks beyond the dimension bound for the longest chain
follow from the uniform image theorem. The two lower ranks have
independent proofs from explicit scalar operators.
-/

namespace BinomialPowerSums.SeedGalois

open SeedJordan

attribute [local instance] FifthComplex.parameter
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_seven_image : ClassicalImage 7 (alternatingFrame 7 (by decide)) :=
  alternating_classical_image 7 (by decide)

theorem alternating_eight_image : ClassicalImage 8 (alternatingFrame 8 (by decide)) :=
  alternating_classical_image 8 (by decide)

theorem alternating_nine_image : ClassicalImage 9 (alternatingFrame 9 (by decide)) :=
  alternating_classical_image 9 (by decide)

theorem alternating_classical_four_to_nine {r : ℕ} (hr : 4 ≤ r) (hs : r ≤ 9) :
    ClassicalImage r (alternatingFrame r (by omega)) := by
  interval_cases r
  · exact alternating_four_image
  · exact alternating_five_image
  · exact alternating_six_image
  · exact alternating_seven_image
  · exact alternating_eight_image
  · exact alternating_nine_image

end BinomialPowerSums.SeedGalois
