import BinomialPowerSums.CartierCrossingFrame
import BinomialPowerSums.EtaleCrossingTransversality

/-! # Coordinate strata of the logarithmic Cartier frame on an étale chart -/
namespace BinomialPowerSums.CartierCrossing
open MvPolynomial CrossingResidue
noncomputable section
variable {k A J : Type*} [CommRing k] [CommRing A] {n d : ℕ}
variable [Algebra (MvPolynomial (Fin d) k) A] [Module.Flat (MvPolynomial (Fin d) k) A]
variable (normal : J ↪ Fin d)

/-- In any ordered exterior basis wedge, the normal factors are polynomial
coordinates and the tangential factors are one. All residual strata thus
satisfy cancellation in each omitted direction. -/
theorem transverse_chartFactor (s : Fin n ↪o Fin d) (N : Finset (Fin n)) (w : ℕ) :
    transverse (fun i => chartFactor normal
      (fun j => algebraMap (MvPolynomial (Fin d) k) A (X (normal j))) (s i)) N w := by
  apply transverse_flat_coordinates (k:=k) s.toEmbedding (Set.range normal)
  · intro i hi
    obtain ⟨a,ha⟩ := hi
    change chartFactor normal _ (s i) = algebraMap (MvPolynomial (Fin d) k) A (X (s i))
    change normal a = s i at ha
    rw [← ha,chartFactor_normal]
  · intro i hi
    exact chartFactor_other normal _ _ hi

/-- Restriction to the open complement of the coordinate boundary is
injective on functions of the étale chart. -/
theorem injective_chart_localization [Fintype J] (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away (∏ j,algebraMap (MvPolynomial (Fin d) k) A (X (normal j))) S] :
    Function.Injective (algebraMap A S) :=
  injective_coordinate_localization (k:=k) Finset.univ normal S

end
end BinomialPowerSums.CartierCrossing
