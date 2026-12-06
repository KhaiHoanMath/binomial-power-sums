import BinomialPowerSums.EtaleDerivations
import BinomialPowerSums.RelativeGeometricFiltration
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Relative one-forms and the connection on an étale chart of the affine line

For an algebra étale over K[x], dx is a basis of the relative Kähler differentials.
Coefficient differentiation lifts with x constant. It commutes with the relative
differential and induces the parameter connection on first de Rham cohomology.
-/

namespace BinomialPowerSums.EtaleCurveDeRham

open KaehlerDifferential RelativePeriodAlgebra Polynomial
open scoped KaehlerDifferential Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable (K A : Type*) [Field K] [Differential K] [CommRing A]
  [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
  [Algebra.FormallyEtale (Polynomial K) A]

abbrev x : A := algebraMap (Polynomial K) A X

/-- The unique lift of the fiber derivative determined by dx/dx=1. -/
def fiber : Derivation K A A := liftEtale A (Polynomial.derivative' (R := K))

/-- The unique lift of coefficient differentiation, with x fixed. -/
def param : Derivation ℤ A A := liftEtale A (Differential.mapCoeffs (A := K))

omit [Differential K] in
@[simp] theorem fiber_x : fiber K A (x K A) = 1 := by
  rw [fiber, x, liftEtale_algebraMap]
  simp

omit [Algebra K A] [IsScalarTower K (Polynomial K) A] in
@[simp] theorem param_x : param K A (x K A) = 0 := by
  rw [param, x, liftEtale_algebraMap, Differential.mapCoeffs_X, map_zero]

@[simp] theorem param_scalar (a : K) :
    param K A (algebraMap K A a) = algebraMap K A a′ := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) A, param, liftEtale_algebraMap]
  change algebraMap (Polynomial K) A (Differential.mapCoeffs (Polynomial.C a)) = _
  rw [Differential.mapCoeffs_C]
  exact (IsScalarTower.algebraMap_apply K (Polynomial K) A a′).symm

private theorem coeff_commute (p : Polynomial K) :
    Differential.mapCoeffs p.derivative = (Differential.mapCoeffs p).derivative := by
  ext n
  simp only [Differential.coeff_mapCoeffs, Polynomial.coeff_derivative]
  rw [Derivation.leibniz]
  simp [smul_eq_mul, mul_comm]

theorem commute (a : A) : param K A (fiber K A a) = fiber K A (param K A a) := by
  have e : ⁅param K A, (fiber K A).restrictScalars ℤ⁆ = 0 := by
    apply etale_derivation_ext (A := Polynomial K) A
    intro p
    change param K A (fiber K A (algebraMap _ A p)) - fiber K A (param K A (algebraMap _ A p)) = 0
    simp only [fiber, param, liftEtale_algebraMap, Polynomial.derivative'_apply, coeff_commute, sub_self]
  exact sub_eq_zero.mp (Derivation.congr_fun e a)

/-- Writing a relative differential as a multiple of dx. -/
def formEquiv : Ω[A⁄K] ≃ₗ[A] A := by
  let u := (fiber K A).liftKaehlerDifferential
  let v := LinearMap.toSpanSingleton A (Ω[A⁄K]) (D K A (x K A))
  have huv : u.comp v = LinearMap.id := by
    apply LinearMap.ext
    intro a
    simp [u, v, Derivation.liftKaehlerDifferential_comp_D]
  have hvu : v.comp u = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply etale_derivation_ext (A := Polynomial K) A
    intro p
    have ee : ((v.comp u).compDer (D K A)).compAlgebraMap (Polynomial K) =
        (LinearMap.id.compDer (D K A)).compAlgebraMap (Polynomial K) := by
      apply Polynomial.derivation_ext
      change v (u (D K A (x K A))) = D K A (x K A)
      simp [u, v, Derivation.liftKaehlerDifferential_comp_D]
    exact Derivation.congr_fun ee p
  exact LinearEquiv.ofLinearMap u v huv hvu

omit [Differential K] in
@[simp] theorem formEquiv_D (a : A) : formEquiv K A (D K A a) = fiber K A a :=
  (fiber K A).liftKaehlerDifferential_comp_D a

omit [Differential K] in
/-- Every two-form vanishes, so all one-forms are closed. -/
theorem twoForm_eq_zero (v : ⋀[A]^2 Ω[A⁄K]) : v = 0 := by
  let b := (Module.Basis.singleton (Fin 1) A).map (formEquiv K A).symm
  apply (b.exteriorPower 2).repr.injective
  ext s
  have h := Finset.card_le_univ s.1
  rw [s.2, Fintype.card_fin] at h
  omega

/-- The module of first relative de Rham cohomology on the affine chart. -/
abbrev H1 := Ω[A⁄K] ⧸ (D K A).toLinearMap.range

/-- The class of a(x) dx. -/
def classOf (a : A) : H1 K A :=
  (D K A).toLinearMap.range.mkQ ((formEquiv K A).symm a)

omit [Differential K] in
theorem classOf_fiber (a : A) : classOf K A (fiber K A a) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨a, (formEquiv K A).injective (by simp)⟩

/-- The parameter lifts to functions and preserves the base-field derivation. -/
def functionConnection : PeriodSubquotient.Connection K A where
  deriv := (param K A).toLinearMap.toAddMonoidHom
  leibniz k a := by
    change param K A (k • a) = _
    simp [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, mul_comm]

/-- The lifted Lie derivative on one-forms has x horizontal. -/
def formConnection : PeriodSubquotient.Connection K Ω[A⁄K] where
  deriv := (formEquiv K A).symm.toLinearMap.toAddMonoidHom.comp
    ((param K A).toLinearMap.toAddMonoidHom.comp (formEquiv K A).toLinearMap.toAddMonoidHom)
  leibniz k ω := by
    apply (formEquiv K A).injective
    change formEquiv K A ((formEquiv K A).symm (param K A (formEquiv K A (k • ω)))) = _
    rw [LinearEquiv.apply_symm_apply]
    change _ = formEquiv K A (k′ • ω + k • (formEquiv K A).symm (param K A (formEquiv K A ω)))
    have sm (k : K) (v : Ω[A⁄K]) : formEquiv K A (k • v) = k • formEquiv K A v :=
      ((formEquiv K A).restrictScalars K).map_smul k v
    rw [sm, map_add, sm, sm, LinearEquiv.apply_symm_apply]
    exact (functionConnection K A).leibniz k _

theorem D_horizontal :
    (functionConnection K A).Horizontal (formConnection K A) (D K A).toLinearMap := by
  intro a
  apply (formEquiv K A).injective
  change formEquiv K A (D K A (param K A a)) =
    formEquiv K A ((formEquiv K A).symm (param K A (formEquiv K A (D K A a))))
  simp [commute]

/-- The induced connection on the quotient of relative one-forms by exact forms. -/
def connection : PeriodSubquotient.Connection K (H1 K A) :=
  (formConnection K A).quotient _ (D_horizontal K A).range_stable

theorem connection_classOf (a : A) :
    (connection K A).deriv (classOf K A a) = classOf K A (param K A a) := by
  change (D K A).toLinearMap.range.mkQ
    ((formEquiv K A).symm (param K A (formEquiv K A ((formEquiv K A).symm a)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end
end BinomialPowerSums.EtaleCurveDeRham
