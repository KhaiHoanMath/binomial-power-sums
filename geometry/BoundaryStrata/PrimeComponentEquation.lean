import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.RingTheory.Ideal.Maximal

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry Scheme Scheme.IdealSheafData TopologicalSpace
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} (Z : Closeds X) (V : X.affineOpens)

/-- On any affine open meeting a reduced irreducible component, its
vanishing ideal is prime. -/
theorem componentIdeal_prime (hZ : IsIrreducible (Z : Set X))
    (hV : ((Z : Set X) ∩ V.1).Nonempty) : ((vanishingIdeal Z).ideal V).IsPrime := by
  change (PrimeSpectrum.vanishingIdeal (V.2.fromSpec ⁻¹' (Z : Set X))).IsPrime
  apply PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp
  haveI : IsOpenImmersion (IsAffineOpen.fromSpec (U := V.1) V.2) := IsAffineOpen.isOpenImmersion_fromSpec V.2
  apply hZ.preimage (Scheme.Hom.isOpenEmbedding (IsAffineOpen.fromSpec (U := V.1) V.2))
  rwa [V.2.range_fromSpec]

/-- A nonzero equation cutting out a reduced irreducible component
on a meeting affine open is a prime element. -/
theorem prime_componentEquation (hZ : IsIrreducible (Z : Set X))
    (hV : ((Z : Set X) ∩ V.1).Nonempty) (t : Γ(X,V.1)) (ht : t ≠ 0)
    (he : (vanishingIdeal Z).ideal V = Ideal.span {t}) : Prime t := by
  apply (Ideal.span_singleton_prime ht).mp
  exact he ▸ componentIdeal_prime Z V hZ hV

end BinomialPowerSums.BoundaryResolution
