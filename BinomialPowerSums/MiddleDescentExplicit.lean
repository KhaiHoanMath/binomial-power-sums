import BinomialPowerSums.MiddleDescentDixon
import BinomialPowerSums.MiddleDescentJets

/-! # The normalized Picard–Fuchs operator and its two independent lifts

The coefficients are ordered by increasing derivative order. In the
proper group one can take any lift of the restricted invariant form.
That class and its first Gauss–Manin derivative are linearly independent.
-/
namespace BinomialPowerSums.DixonElliptic.Affine
open CategoryTheory AlgebraicGeometry ProjectiveModel
open RelativePeriodAlgebra PeriodSubquotient DifferentialBound ParameterCotangent
open scoped PowerSeries LaurentSeries HahnSeries RatFunc
noncomputable section
attribute [local instance] rationalParameter HasDerivedCategory.standard dixon_smooth
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
local notation "T" => (RatFunc.X : K)
local notation "F" => (PowerSeries.mk fun n => (alternating 3 n : ℚ))
local notation "E" => LaurentSeries ℚ

private def rawEquation : Fin (2+1) → K := ![-6,1-54*T,T*(1-27*T)]

private theorem raw_annihilates :
    ∑ i : Fin (2+1), rawEquation i • laurentJet F i.val = 0 := by
  let a : K := 1 - 54 * T
  let b : K := T * (1 - 27 * T)
  have hpf := periodKernel_picardFuchs
  rw [diagonal_periodKernel] at hpf
  have h : algebraMap K E b * (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ F) : E) +
      algebraMap K E a * (PowerSeries.derivative ℚ F : E) - 6 * (F : E) = 0 := by
    simpa only [picardFuchs, a, b, map_mul, map_add, map_sub, map_zero, map_one,
      map_ofNat, RatFunc.coe_X, HahnSeries.ofPowerSeries_X] using
      congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hpf
  rw [Fin.sum_univ_three]
  change algebraMap K E (-6) * (F : E) + algebraMap K E a * (PowerSeries.derivative ℚ F : E)
    + algebraMap K E b * (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ F) : E) = 0
  rw [map_neg, map_ofNat]
  linear_combination h

/-- Divide the polynomial Picard–Fuchs operator by z(1−27z). -/
def monicEquation (i : Fin (2+1)) : K :=
  (T*(1-27*T))⁻¹ * rawEquation i

theorem monicEquation_last : monicEquation (Fin.last 2) = 1 := by
  apply inv_mul_cancel₀
  exact mul_ne_zero RatFunc.X_ne_zero (right_ne_zero_of_mul generic_discriminant)

theorem monicEquation_annihilates : RationalOperatorAnnihilates monicEquation F := by
  change ∑ i : Fin (2+1), monicEquation i • laurentJet F i.val = 0
  simp only [monicEquation,mul_smul,← Finset.smul_sum,raw_annihilates,smul_zero]

theorem monicEquation_unique {M : Fin (2+1) → K}
    (hm : RationalOperatorAnnihilates M F) (hl : M (Fin.last 2) = 1) :
    M = monicEquation :=
  (existsUnique_monic_of_least least_rational_order_two).unique ⟨hl,hm⟩
    ⟨monicEquation_last,monicEquation_annihilates⟩

theorem monicEquation_projective :
    let D := scalarOperatorConnection (differentialCoefficients monicEquation)
    ProjectiveDegree 1 D ∧ IsLeast {j | SmoothDegree j D} 1 :=
  least_projective_minimal monicEquation_annihilates
    (by rw [monicEquation_last]; exact one_ne_zero)

local notation "GM" => gaussManinConnection (toBase T) 1
local notation "R" => MiddleDescent.Etale.onH A (toBase T) chartInSmoothProper etaleChart_over
local notation "v₀" => MiddleDescent.Etale.affineClass A inverseY

/-- The restricted invariant class has a lift, and the first two
derivative classes of every such lift are linearly independent. -/
theorem proper_invariant_jets :
    (∃ x, R x = v₀) ∧ ∀ x, R x = v₀ →
      LinearIndependent K (fun i : Fin 2 => ((GM).deriv^[i.val]) x) := by
  constructor
  · exact MiddleDescent.Etale.lift_of_regular A (toBase T) chartInSmoothProper etaleChart_over
      (higherSheaf_isZero T generic_discriminant 2 le_rfl)
      inverseY (properInvariantForm T RatFunc.X_ne_zero generic_discriminant)
      properInvariantForm_etale
  · intro x hx
    have h := MiddleDescent.Etale.exact_chart A (toBase T) chartInSmoothProper etaleChart_over
    exact MiddleDescent.independent_jets_of_lift R
      (MiddleDescent.Etale.onH_horizontal A (toBase T) chartInSmoothProper etaleChart_over)
      (MiddleDescent.Etale.affineClass A) (MiddleDescent.Etale.affineClass_horizontal A h)
      coefficientPeriod coefficientPeriod_horizontal coefficientPeriod_factors
      inverseY x hx coefficientPeriod_inverseY least_rational_order_two

end
end BinomialPowerSums.DixonElliptic.Affine
