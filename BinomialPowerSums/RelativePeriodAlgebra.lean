import BinomialPowerSums.EtaleDerivations
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Algebraic coordinates for a relative period

The coordinate ring is formed by inverting the polar denominator together
with the torus variables. The fiber partial derivatives and the derivative of
the parameter extend uniquely to this localization. They commute there, just
as on the polynomial ring before localization.
-/

namespace BinomialPowerSums.RelativePeriodAlgebra

open MvPolynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {K σ : Type*} [Field K]

/-- The coordinate ring of the principal open defined by the denominator. -/
abbrev CoordinateRing (P : MvPolynomial σ K) := Localization.Away P

/-- The image of a fiber coordinate on the principal open. -/
abbrev coordinate (P : MvPolynomial σ K) (i : σ) : CoordinateRing P :=
  algebraMap _ _ (X i : MvPolynomial σ K)

/-- Partial differentiation with respect to a fiber coordinate. -/
def fiberDerivative (P : MvPolynomial σ K) (i : σ) : Derivation K (CoordinateRing P) (CoordinateRing P) :=
  liftEtale _ (pderiv i : Derivation K (MvPolynomial σ K) _)

@[simp] theorem fiberDerivative_algebraMap (P p : MvPolynomial σ K) (i : σ) :
    fiberDerivative P i (algebraMap _ _ p) = algebraMap _ _ (pderiv i p) :=
  liftEtale_algebraMap _ _ _

/-- Fiber partial derivatives commute on the localization. -/
theorem fiber_fiber_commute (P : MvPolynomial σ K) (i j : σ) :
    Function.Commute (fiberDerivative P i) (fiberDerivative P j) := by
  have hpoly : ⁅(pderiv i : Derivation K (MvPolynomial σ K) _), (pderiv j : Derivation K (MvPolynomial σ K) _)⁆ = 0 := by
    classical
    apply MvPolynomial.derivation_ext
    intro v
    simp [Derivation.commutator_apply, pderiv_X, Pi.single_apply, apply_ite]
  have h : ⁅fiberDerivative P i, fiberDerivative P j⁆ = 0 := by
    apply etale_derivation_ext (A := MvPolynomial σ K) (CoordinateRing P)
    intro p
    simp only [Derivation.commutator_apply, fiberDerivative_algebraMap, Derivation.zero_apply]
    apply sub_eq_zero.mpr
    apply congrArg (algebraMap _ _)
    exact sub_eq_zero.mp (Derivation.congr_fun hpoly p)
  intro f
  exact sub_eq_zero.mp (Derivation.congr_fun h f)

/-- A quotient rule in the coordinate ring, valid without embedding it in a field.
Here `f` represents the quotient `a/b`. -/
theorem quotient_rule {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) {a b f : S} (hf : f*b = a) :
    b^2*d f = b*d a - a*d b := by
  rw [← hf, d.leibniz]
  simp only [smul_eq_mul]
  ring

variable [Differential K]

private def coefficientAdd : MvPolynomial σ K →+ MvPolynomial σ K where
  toFun := AddMonoidAlgebra.map Differential.deriv.toLinearMap.toAddMonoidHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem coeff_coefficientAdd (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (coefficientAdd p) = Differential.deriv (coeff m p) := rfl

/-- Differentiate the coefficients of a multivariate polynomial, keeping its
variables constant. -/
def coefficientDerivative : Derivation ℤ (MvPolynomial σ K) (MvPolynomial σ K) :=
  Derivation.mk' coefficientAdd.toIntLinearMap fun p q => by
    classical
    change coefficientAdd (p*q) = p * coefficientAdd q + q * coefficientAdd p
    rw [mul_comm q (coefficientAdd p)]
    ext m
    simp only [coeff_coefficientAdd, coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul, coeff_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_comm]

@[simp] theorem coefficientDerivative_coeff (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (coefficientDerivative p) = Differential.deriv (coeff m p) := rfl

@[simp] theorem coefficientDerivative_C (c : K) :
    coefficientDerivative (C c : MvPolynomial σ K) = C (Differential.deriv c) := by
  classical
  ext m
  simp only [coefficientDerivative_coeff, coeff_C]
  split_ifs <;> simp

@[simp] theorem coefficientDerivative_X (i : σ) :
    coefficientDerivative (X i : MvPolynomial σ K) = 0 := by
  classical
  ext m
  simp only [coefficientDerivative_coeff, coeff_X, coeff_zero]
  split_ifs <;> simp

private theorem coefficientDerivative_pderiv (i : σ) (p : MvPolynomial σ K) :
    coefficientDerivative (pderiv i p) = pderiv i (coefficientDerivative p) := by
  ext m
  simp [coeff_pderiv, mul_comm]

/-- Parameter differentiation on the localized coordinate ring. -/
def parameterDerivative (P : MvPolynomial σ K) : Derivation ℤ (CoordinateRing P) (CoordinateRing P) :=
  liftEtale (CoordinateRing P) (coefficientDerivative (σ := σ) (K := K))

@[simp] theorem parameterDerivative_polynomial (P p : MvPolynomial σ K) :
    parameterDerivative P (algebraMap _ _ p) = algebraMap _ _ (coefficientDerivative p) :=
  liftEtale_algebraMap (CoordinateRing P) (coefficientDerivative (σ := σ) (K := K)) p

@[simp] theorem parameter_algebraMap (P : MvPolynomial σ K) (k : K) :
    parameterDerivative P (algebraMap K _ k) = algebraMap K _ (Differential.deriv k) := by
  simp only [IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (CoordinateRing P),
    MvPolynomial.algebraMap_eq, parameterDerivative_polynomial, coefficientDerivative_C]

@[simp] theorem parameter_coordinate (P : MvPolynomial σ K) (i : σ) :
    parameterDerivative P (coordinate P i) = 0 := by simp [coordinate]

/-- The base parameter derivative and each fiber derivative commute. -/
theorem parameter_fiber_commute (P : MvPolynomial σ K) (i : σ) :
    Function.Commute (parameterDerivative P) (fiberDerivative P i) := by
  have h : ⁅parameterDerivative P, (fiberDerivative P i).restrictScalars ℤ⁆ = 0 := by
    apply etale_derivation_ext (A := MvPolynomial σ K) (CoordinateRing P)
    intro p
    simp [Derivation.commutator_apply, coefficientDerivative_pderiv]
  intro f
  exact sub_eq_zero.mp (Derivation.congr_fun h f)

end
end BinomialPowerSums.RelativePeriodAlgebra
