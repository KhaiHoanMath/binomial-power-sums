import BinomialPowerSums.SeedRamifiedSolutions
import BinomialPowerSums.SeedJordanSigned

/-! # The two binomial parameters as cyclic covers

Both substitutions are compared with the logarithmic differential
field of the actual seed solutions. In the alternating case the
rotation by `i` removes the negative sign in the quadratic parameter.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open SeedJordan PrincipalAnnihilator DifferentialBound HarmonicPeriods
local notation "onePos" => (show 0 < (1 : ℕ) by decide)
local notation "twoPos" => (show 0 < (2 : ℕ) by decide)

theorem rotate_one (a : L) : rotate (one_ne_zero : (1 : ℂ) ≠ 0) a = a := by
  ext n
  rw [rotate_coeff,one_zpow,one_mul]

theorem pull_one (a : L) : pull onePos a = a := by
  ext n
  simpa using pull_coeff onePos a n

theorem rotate_signedPull (a : L) :
    rotate Complex.I_ne_zero (signedPull a) = pull twoPos a := by
  ext n
  rw [rotate_coeff]
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [signedPull_coeff,zpow_mul]
    have hI : Complex.I ^ (2 : ℤ) = -1 := by norm_num
    rw [hI,← mul_assoc,← mul_zpow]
    simpa using (pull_coeff twoPos a m).symm
  · rw [signedPull_coeff_off _ _ hn,mul_zero,pull_coeff_off twoPos a n (by simpa using hn)]

section Ordinary

attribute [local instance] logBaseAlgebra
local instance ordinaryDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinaryDifferentialAlgebra : DifferentialAlgebra QK E where
  deriv_algebraMap a := by
    change QuarticJet.Frobenius.logDerivative (coefficient (baseMap a)) =
      coefficient (baseMap (rationalParameter.deriv a))
    rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
    exact congrArg coefficient (baseMap_derivative a)

theorem ordinary_cover : IsCover onePos (one_ne_zero : (1 : ℂ) ≠ 0) where
  scalar a := by
    rw [evaluate_C,pull_one]
    change coefficient (baseMap a) = _
    exact congrArg coefficient ((rotate _).eq_symm_apply.mpr (rotate_one _))
  chain y := by
    have hz : baseMap z = x := by
      rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
      rfl
    rw [Nat.cast_one,one_mul,show algebraMap QK E z = coefficient x from congrArg coefficient hz]
    rfl

attribute [local instance] ordinaryDifferentialAlgebra

theorem ordinary_frame {f : PowerSeries ℚ} (hμ : IsLeast {j | HasRationalOrderAtMost j f} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R f)
    (hl : R (Fin.last n) ≠ 0) (g : Fin n → E)
    (hsol : ∀ i, ∑ j, FifthComplex.logarithmAlgebra.algebraMap (ofRational (R j)) *
      (QuarticJet.Frobenius.logDerivative^[j.val]) (g i) = 0)
    (hi : LinearIndependent ℂ g)
    (hp : ∀ i, ∃ p : L[X], g i = inc p ∧ ∀ k, b ≤ k → p.coeff k = 0) :
    HasFrameAt (by decide : 0 < 1) (scalarOperatorConnection (differentialCoefficients R)) b :=
  ordinary_cover.hasFrame_of_scalar hμ hR hl g hsol hi hp

end Ordinary

section Alternating

@[instance_reducible] def signedRationalAlgebra : Algebra QK E :=
  (signedMap.comp ofRational).toAlgebra

attribute [local instance] signedRationalAlgebra signedDifferential

theorem signedRationalDifferentialAlgebra : DifferentialAlgebra QK E where
  deriv_algebraMap a := by
    change signedDerivative (signedMap (ofRational a)) =
      signedMap (ofRational (rationalParameter.deriv a))
    rw [signedMap_derivative,FifthComplex.parameter_rational]

theorem alternating_cover : IsCover twoPos Complex.I_ne_zero where
  scalar a := by
    rw [evaluate_C]
    change coefficient (signedPull (baseMap a)) = _
    exact congrArg coefficient ((rotate _).eq_symm_apply.mpr (rotate_signedPull _))
  chain y := by
    have hz : baseMap z = x := by
      rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
      rfl
    change (↑(2 : ℕ) : E) * (coefficient (signedPull (baseMap z)) * signedDerivative y) = _
    rw [hz,signedPull_x,map_neg,map_pow,signedDerivative,Derivation.smul_apply,smul_eq_mul,
      Nat.cast_ofNat,← mul_assoc (2 : E),
      show (2 : E) * (-coefficient x ^ 2) = coefficient x * (-(2 * coefficient x)) by ring,
      mul_assoc,mul_inv_cancel_left₀ two_x_ne]

attribute [local instance] signedRationalDifferentialAlgebra

theorem alternating_frame {f : PowerSeries ℚ} (hμ : IsLeast {j | HasRationalOrderAtMost j f} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R f)
    (hl : R (Fin.last n) ≠ 0) (g : Fin n → E)
    (hsol : ∀ i, ∑ j, signedMap (ofRational (R j)) *
      (signedDerivative^[j.val]) (g i) = 0)
    (hi : LinearIndependent ℂ g)
    (hp : ∀ i, ∃ p : L[X], g i = inc p ∧ ∀ k, b ≤ k → p.coeff k = 0) :
    HasFrameAt (by decide : 0 < 2) (scalarOperatorConnection (differentialCoefficients R)) b :=
  alternating_cover.hasFrame_of_scalar hμ hR hl g hsol hi hp

end Alternating

end
end BinomialPowerSums.GeometricObstruction.Ramified
