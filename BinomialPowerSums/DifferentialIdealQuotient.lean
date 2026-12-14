import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotients by differential ideals

A derivation descends to a quotient by an ideal that it preserves.
The quotient map is differential, and a compatible base derivation
remains compatible after passage to the quotient.
-/

namespace BinomialPowerSums.DifferentialIdeal

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {R : Type*} [CommRing R] [Differential R]

/-- Stability under the specified derivation. -/
def Stable (I : Ideal R) : Prop := ∀ x ∈ I, x′ ∈ I

@[instance_reducible] def quotientDifferential (I : Ideal R) (hI : Stable I) :
    Differential (R ⧸ I) where
  deriv := Derivation.liftOfSurjective (f := (Ideal.Quotient.mkₐ ℤ I))
    Ideal.Quotient.mk_surjective (fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hI x (Ideal.Quotient.eq_zero_iff_mem.mp hx)))

theorem quotient_derivative (I : Ideal R) (hI : Stable I) (x : R) :
    let := quotientDifferential I hI
    (Ideal.Quotient.mk I x)′ = Ideal.Quotient.mk I x′ := by
  let := quotientDifferential I hI
  exact Derivation.liftOfSurjective_apply _ _ x

theorem quotientDifferentialAlgebra {K : Type*} [CommRing K] [Differential K]
    [Algebra K R] [DifferentialAlgebra K R]
    (I : Ideal R) (hI : Stable I) :
    let := quotientDifferential I hI
    DifferentialAlgebra K (R ⧸ I) := by
  let := quotientDifferential I hI
  refine ⟨fun a => ?_⟩
  change (Ideal.Quotient.mk I (algebraMap K R a))′ = _
  rw [quotient_derivative,deriv_algebraMap]
  rfl

end
end BinomialPowerSums.DifferentialIdeal
