import BinomialPowerSums.FranelTraceEquation
import BinomialPowerSums.DixonEllipticPeriod
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # The ordinary cubic as a pullback of the Dixon period

The full generating series of the ordinary cubic is the invariant period
of the Dixon elliptic family after the rational parameter substitution
`z ↦ z²/(1-2z)³` and multiplication by `1/(1-2z)`.
The proof takes place in formal power series, including at the ramified
point of the substitution, and uses the two exact differential equations.
-/
namespace BinomialPowerSums.Franel.DixonPullback
open PowerSeries
noncomputable section
local notation "S" => PowerSeries ℚ
local notation "D" => derivative ℚ

/-- The gauge factor of the rational pullback. -/
def gauge : S := rescale 2 ((invOneSubPow ℚ 1).val)

theorem gauge_unit : (1-2*X : S)*gauge=1 := by
  have h := (invOneSubPow ℚ 1).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  simpa [gauge, map_ofNat PowerSeries.C] using congrArg (rescale (2 : ℚ)) h

@[simp] theorem constant_gauge : constantCoeff gauge = 1 := by
  simpa using congrArg constantCoeff gauge_unit

private theorem derivative_two : D (2 : S)=0 := (D).map_natCast 2
private theorem derivative_eight : D (8 : S)=0 := (D).map_natCast 8

theorem derivative_gauge : D gauge = 2*gauge^2 := by
  have h := congrArg D gauge_unit
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero,
    derivative_two, derivative_X, smul_eq_mul] at h
  linear_combination gauge*h - D gauge*gauge_unit

/-- The parameter of the Dixon cubic after pullback. -/
def parameter : S := X^2*gauge^3

@[simp] theorem constant_parameter : constantCoeff parameter=0 := by
  simp [parameter]

theorem parameter_hasSubst : HasSubst parameter :=
  HasSubst.of_constantCoeff_zero constant_parameter

theorem derivative_parameter : D parameter=2*X*(1+X)*gauge^4 := by
  have h := gauge_unit
  simp only [parameter, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, derivative_gauge, smul_eq_mul, nsmul_eq_mul]
  norm_num
  grobner

/-- The exact intertwining identity, without dividing by the derivative
of the parameter substitution at its ramification point. -/
theorem pullback_operator (f : S) :
    D (X*parameterPolynomial*D (gauge*subst parameter f)) -
      (2+8*X)*(gauge*subst parameter f) =
    4*X*(1+X)*gauge^3 * subst parameter
      (X*(1-27*X)*D (D f)+(1-54*X)*D f-6*f) := by
  have h := gauge_unit
  let e : S →ₐ[ℚ] S := substAlgHom parameter_hasSubst
  have he (a : S) : e a = subst parameter a := congrFun (coe_substAlgHom _) a
  have heX : e X=parameter := substAlgHom_X _
  have heq : subst parameter
      (X*(1-27*X)*D (D f)+(1-54*X)*D f-6*f) =
      parameter*(1-27*parameter)*subst parameter (D (D f)) +
        (1-54*parameter)*subst parameter (D f)-6*subst parameter f := by
    rw [← he (X*(1-27*X)*D (D f)+(1-54*X)*D f-6*f)]
    simp only [map_sub, map_add, map_mul, map_ofNat, map_one, heX]
    simp only [he]
  rw [heq]
  simp only [parameterPolynomial, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_subst parameter_hasSubst, derivative_parameter, derivative_gauge,
    derivative_X, Derivation.map_one_eq_zero, derivative_two, derivative_eight,
    map_sub, map_add, smul_eq_mul, nsmul_eq_mul]
  simp only [parameter]
  norm_num
  grobner

def dixonSeries : S := mk fun n => (alternating 3 n : ℚ)

theorem dixon_equation :
    X*(1-27*X)*D (D dixonSeries) + (1-54*X)*D dixonSeries - 6*dixonSeries=0 := by
  simpa only [DixonElliptic.picardFuchs, DixonElliptic.diagonal_periodKernel,
    dixonSeries] using DixonElliptic.periodKernel_picardFuchs

def pulledPeriod : S := gauge*subst parameter dixonSeries

theorem pulledPeriod_equation :
    D (X*parameterPolynomial*D pulledPeriod)=(2+8*X)*pulledPeriod := by
  have h := pullback_operator dixonSeries
  rw [dixon_equation, ← coe_substAlgHom parameter_hasSubst, map_zero, mul_zero] at h
  simpa only [coe_substAlgHom, pulledPeriod] using sub_eq_zero.mp h

@[simp] theorem constant_pulledPeriod : constantCoeff pulledPeriod=1 := by
  have hd : constantCoeff (dixonSeries-1)=0 := by simp [dixonSeries]
  have h := constantCoeff_subst_eq_zero constant_parameter (dixonSeries-1) hd
  change constantCoeff (subst parameter (dixonSeries-1))=0 at h
  rw [← coe_substAlgHom parameter_hasSubst, map_sub, map_one, map_sub, map_one] at h
  simpa [pulledPeriod, constant_gauge, ← coe_substAlgHom parameter_hasSubst] using
    sub_eq_zero.mp h

/-- Exact formal period transformation for the complete ordinary cubic
generating series. -/
theorem ordinary_cubic_eq_pulled_dixon : primarySeries=pulledPeriod := by
  have h := self_adjoint_zero_of_constant_zero
    (X*parameterPolynomial) (2+8*X) (primarySeries-pulledPeriod)
    (by simp) (by
      change coeff (0+1) (X*parameterPolynomial)≠0
      rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
      norm_num [parameterPolynomial])
    (by simp [primarySeries]) (by
      simp only [map_sub,mul_sub]
      rw [primary_self_adjoint,pulledPeriod_equation])
  exact sub_eq_zero.mp h

end
end BinomialPowerSums.Franel.DixonPullback
