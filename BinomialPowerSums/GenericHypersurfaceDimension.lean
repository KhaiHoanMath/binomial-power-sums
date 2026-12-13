import BinomialPowerSums.TorusHypersurface
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Dimension of the literal generic hypersurfaces

The two successive localizations preserve transcendence degree over the
constant field. Passing from the constant field to its one-variable
rational function field removes exactly one parameter. The resulting
statement concerns the actual coordinate quotient.
-/

namespace BinomialPowerSums.GenericHypersurface
open scoped TensorProduct
noncomputable section

private theorem localization_injective {R A : Type} [CommRing R] [IsDomain R]
    [CommRing A] [Nontrivial A] [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    Function.Injective (algebraMap R A) := by
  apply IsLocalization.injective A (M := M)
  intro m hm
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  have hu := IsLocalization.map_units A (⟨m,hm⟩ : M)
  change IsUnit ((algebraMap R A) m) at hu
  rw [h,map_zero] at hu
  exact not_isUnit_zero hu

/-- A nonempty localization of a domain preserves transcendence degree. -/
theorem localization_trdeg {k R A : Type} [Field k] [CommRing R] [IsDomain R]
    [CommRing A] [Nontrivial A] [Algebra k R] [Algebra k A] [Algebra R A]
    [IsScalarTower k R A] (M : Submonoid R) [IsLocalization M A] :
    Algebra.trdeg k A = Algebra.trdeg k R := by
  have : NoZeroDivisors A := IsLocalization.noZeroDivisors M
  have : FaithfulSMul R A :=
    (faithfulSMul_iff_algebraMap_injective R A).mpr (localization_injective M)
  have : Algebra.IsAlgebraic R A := IsLocalization.isAlgebraic A M
  have h := trdeg_add_eq k R (A := A)
  have hz : Algebra.trdeg R A = 0 := trdeg_eq_zero
  rw [hz,add_zero] at h
  exact h.symm

theorem rational_parameter_trdeg : Algebra.trdeg ℚ (RatFunc ℚ) = 1 := by
  rw [localization_trdeg (k := ℚ) (A := RatFunc ℚ) (nonZeroDivisors (Polynomial ℚ))]
  exact Polynomial.trdeg_of_isDomain

variable (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (S : R)
local notation "K" => RatFunc ℚ

/-- The generic hypersurface has one less parameter than its ambient
rational affine variety, measured by transcendence degree. -/
theorem fiber_trdeg_add_one [Nontrivial (Fiber R S)] :
    1 + Algebra.trdeg K (Fiber R S) = Algebra.trdeg ℚ R := by
  let : Algebra (Family R S) (Fiber R S) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization
      (Algebra.algebraMapSubmonoid (Family R S) (nonZeroDivisors (Polynomial ℚ)))
      (Fiber R S) := IsLocalization.tensorRight K _
  have : Nontrivial (Family R S) := (algebraMap (Family R S) (Fiber R S)).domain_nontrivial
  have : NoZeroDivisors (Family R S) := IsLocalization.noZeroDivisors (Submonoid.powers S)
  have : IsDomain (Family R S) := NoZeroDivisors.to_isDomain _
  have : NoZeroDivisors (Fiber R S) := IsLocalization.noZeroDivisors
    (Algebra.algebraMapSubmonoid (Family R S) (nonZeroDivisors (Polynomial ℚ)))
  have h₁ : Algebra.trdeg ℚ (Family R S) = Algebra.trdeg ℚ R :=
    localization_trdeg (Submonoid.powers S)
  have h₂ : Algebra.trdeg ℚ (Fiber R S) = Algebra.trdeg ℚ (Family R S) :=
    localization_trdeg
      (Algebra.algebraMapSubmonoid (Family R S) (nonZeroDivisors (Polynomial ℚ)))
  have h := trdeg_add_eq ℚ K (A := Fiber R S)
  rw [rational_parameter_trdeg,h₂,h₁] at h
  exact h

/-- The dimension identity applies to the literal quotient by `1-zS`. -/
theorem coordinateRing_trdeg_add_one [Nontrivial (CoordinateRing R S)] :
    1 + Algebra.trdeg K (CoordinateRing R S) = Algebra.trdeg ℚ R := by
  have : Nontrivial (Fiber R S) := (presentation R S).symm.toRingHom.domain_nontrivial
  rw [(presentation R S).trdeg_eq]
  exact fiber_trdeg_add_one R S

end
end BinomialPowerSums.GenericHypersurface

namespace BinomialPowerSums.TorusHypersurface
noncomputable section

theorem torus_trdeg (d : ℕ) : Algebra.trdeg ℚ (Torus d) = d := by
  rw [GenericHypersurface.localization_trdeg (k := ℚ) (A := Torus d)
    (Submonoid.powers (monomial d))]
  simp [MvPolynomial.trdeg_of_isDomain]

/-- The ordinary coordinate algebra has exactly `r-2` independent parameters. -/
theorem ordinary_trdeg (n : ℕ) :
    Algebra.trdeg (RatFunc ℚ) (OrdinaryRing (n+1)) = n := by
  have h := GenericHypersurface.coordinateRing_trdeg_add_one
    (Torus (n+1)) (ordinarySymbol (n+1))
  rw [torus_trdeg] at h
  apply Cardinal.add_one_inj.mp
  rw [add_comm (1 : Cardinal) _] at h
  simpa only [Nat.cast_add,Nat.cast_one] using h

/-- The signed coordinate algebra has the same transcendence degree over
its original parameter field; its quadratic constants add no dimension. -/
theorem alternating_trdeg (n : ℕ) :
    Algebra.trdeg (RatFunc ℚ) (AlternatingRing (n+1)) = n := by
  have h := GenericHypersurface.coordinateRing_trdeg_add_one
    (Torus (n+1)) (alternatingSymbol (n+1))
  rw [torus_trdeg] at h
  apply Cardinal.add_one_inj.mp
  rw [add_comm (1 : Cardinal) _] at h
  simpa only [Nat.cast_add,Nat.cast_one] using h

end
end BinomialPowerSums.TorusHypersurface
