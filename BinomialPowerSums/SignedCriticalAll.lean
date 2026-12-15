import BinomialPowerSums.SeedBlocksAll
import BinomialPowerSums.OrdinaryCriticalVariation
import BinomialPowerSums.SignedCriticalQuadratic
import BinomialPowerSums.JetOrbitEven

/-!
# Theorem 1.4. Full differential Galois images in both families

The full isometry criterion needs one rank-one variation and
irreducibility under unipotents. The dominant singularity gives the
first. Local descent at all finite points together with the Euler
lattice at infinity gives the second. In dimension one we use the
two signs of the central binomial solution directly.
-/

namespace BinomialPowerSums

open FifthComplex SeedJordan SeedGalois

namespace SeedGalois
noncomputable section

attribute [local instance] parameter
local instance allClassicalCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance allClassicalDiffL : Differential L := ⟨CompanionJets.laurentD⟩

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance allClassicalDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

/-- The full isometry group of the ordinary solution space of dimension
⌊(r+1)²/8⌋. The pairing is alternating for odd r and symmetric for even r. -/
theorem ordinary_classical_image (r : ℕ) (hr : 2 ≤ r) :
    ClassicalImage r (ordinaryFrame r hr) := by
  rcases hr.eq_or_lt with rfl | h
  · exact ordinary_two_image
  exact (ordinary_image_iff r hr (ordinary_all_unipotents r h)).mpr (ordinary_all_variation r h)

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

/-- The full isometry group of the normalized alternating solution space
of dimension ⌊r²/4⌋, with the same parity convention as for the ordinary seed. -/
theorem alternating_classical_image (r : ℕ) (hr : 2 ≤ r) :
    ClassicalImage r (alternatingFrame r hr) := by
  rcases hr.eq_or_lt with rfl | h
  · exact alternating_two_image
  exact (alternating_image_iff r hr (alternating_all_unipotents r h)).mpr
    (alternating_all_variation r h)

end Alternating
end
end SeedGalois

/-- The uniform classical image assertion required for simultaneous
collections of derivative tuples. -/
theorem CompanionJets.Label.classicalImage_all (f : CompanionJets.Label) : f.classicalImage := by
  cases f with
  | ordinary s => exact ordinary_classical_image (s+3) (by omega)
  | alternating s => exact alternating_classical_image (s+3) (by omega)

end BinomialPowerSums
