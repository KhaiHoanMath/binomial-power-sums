import BinomialPowerSums.SignedCriticalHigher

/-!
# Alternating exponents twice a prime

For r = 2p, the dimension p² has no proper divisor as large as the
longest block at zero. A single variation therefore gives the full
orthogonal image. The first new case beyond the range handled by
excluding two summands is r = 10.
-/

namespace BinomialPowerSums.SeedGalois

open SeedJordan

attribute [local instance] FifthComplex.parameter
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_twice_prime_image (p : ℕ) (hp : p.Prime) :
    ClassicalImage (2*p) (alternatingFrame (2*p) (by have := hp.two_le; omega)) := by
  have hr : 3 ≤ 2*p := by have := hp.two_le; omega
  exact (alternating_image_iff_prime (2*p) (by omega) hp rfl).mpr
    (alternating_all_variation (2*p) hr)

/-- The full orthogonal group in dimension twenty-five. -/
theorem alternating_ten_image : ClassicalImage 10 (alternatingFrame 10 (by decide)) :=
  alternating_twice_prime_image 5 (by decide)

theorem alternating_classical_four_to_ten {r : ℕ} (hr : 4 ≤ r) (hs : r ≤ 10) :
    ClassicalImage r (alternatingFrame r (by omega)) := by
  rcases eq_or_lt_of_le hs with rfl | h
  · exact alternating_ten_image
  · exact alternating_classical_four_to_nine hr (by omega)

end BinomialPowerSums.SeedGalois
