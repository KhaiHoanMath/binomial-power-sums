import BinomialPowerSums.DixonEllipticPeriod
import BinomialPowerSums.EtaleCurveDeRham
import BinomialPowerSums.RationalParameterDerivative
import BinomialPowerSums.WeierstrassProjectiveClosure
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Etale.StandardEtale

/-! # The de Rham class of the alternating cubic on a smooth affine chart

Inverting the derivative of the Weierstrass equation with respect to y gives
an étale chart over the x-line. There the invariant form is dx/(2y+x+t).
The Picard–Fuchs operator sends it to the differential of a regular function
on this chart, so it annihilates the class for the induced connection on H¹.
-/

namespace BinomialPowerSums.DixonElliptic.Affine

open Polynomial RelativePeriodAlgebra EtaleCurveDeRham
open scoped Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

abbrev K := RatFunc ℚ
abbrev W := (curve (RatFunc.X : K)).toAffine

/-- The standard étale algebra obtained by removing the vertical ramification. -/
def chart : StandardEtalePair (Polynomial K) where
  f := W.polynomial
  monic_f := WeierstrassCurve.Affine.monic_polynomial
  g := W.polynomial.derivative
  cond := ⟨1,0,1,by simp⟩

abbrev A := chart.Ring
instance algebraBase : Algebra K A := ((algebraMap (Polynomial K) A).comp (Polynomial.C : K →+* Polynomial K)).toAlgebra
instance scalarTower : IsScalarTower K (Polynomial K) A := IsScalarTower.of_algebraMap_eq' rfl

/-- This chart is a principal open of the genuine Weierstrass coordinate ring. -/
def chartEquiv : A ≃ₐ[Polynomial K]
    Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative) :=
  chart.equivAwayAdjoinRoot

private theorem derivative_ne_zero : W.polynomial.derivative ≠ 0 := by
  exact Polynomial.derivative_ne_zero.mpr (by simp)

instance : IsDomain A := by
  let g := WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative
  have h : g ≠ 0 := AdjoinRoot.mk_ne_zero_of_natDegree_lt
    WeierstrassCurve.Affine.monic_polynomial derivative_ne_zero
    (Polynomial.natDegree_derivative_lt (by simp))
  let : IsDomain (Localization.Away g) := IsLocalization.Away.isDomain _ h
  exact chartEquiv.toRingEquiv.isDomain_iff.mpr inferInstance

def t : A := algebraMap K A RatFunc.X
def x : A := EtaleCurveDeRham.x K A
def y : A := chart.X
def Y : A := 2 * y + x + t

private theorem equation : y ^ 2 + x * y + t * y = x ^ 3 := by
  have e := chart.hasMap_X.1
  change aeval y W.polynomial = 0 at e
  simp only [WeierstrassCurve.Affine.polynomial, curve, W, map_sub, map_add, map_mul,
    map_pow, aeval_X, aeval_C, map_one, map_zero, one_mul, zero_mul, add_zero] at e
  change y ^ 2 + (x + t) * y - x ^ 3 = 0 at e
  linear_combination e

theorem square_Y : Y ^ 2 = 4 * x ^ 3 + (x + t) ^ 2 :=
  complete_square equation

theorem unit_Y : IsUnit Y := by
  have h := chart.hasMap_X.2
  change IsUnit (aeval y W.polynomial.derivative) at h
  have ep : W.polynomial.derivative = 2 * Polynomial.X + Polynomial.C (Polynomial.X + Polynomial.C RatFunc.X) := by
    simp only [WeierstrassCurve.Affine.polynomial, Polynomial.derivative_sub, Polynomial.derivative_add,
      Polynomial.derivative_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, W, curve, map_one, one_mul, mul_one, zero_mul, zero_add, sub_zero]
    norm_num [map_natCast]
    exact map_ofNat Polynomial.C 2
  rw [ep] at h
  have scal (a : K) : algebraMap (Polynomial K) A (Polynomial.C a) = algebraMap K A a :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) A a).symm
  simpa only [map_add, map_mul, map_ofNat, aeval_X, aeval_C, Y, x, t, EtaleCurveDeRham.x,
    scal, add_assoc] using h

def inverseY : A := ↑(unit_Y.unit⁻¹)

@[simp] theorem Y_mul_inverse : Y * inverseY = 1 := by
  rw [← unit_Y.unit_spec]
  exact Units.val_inv _

/-- The chart's relative de Rham H¹, using its actual module of Kähler differentials. -/
abbrev deRhamH1 := H1 K A

/-- The class of the invariant differential dx/(2y+x+t). -/
def invariantClass : deRhamH1 := classOf K A inverseY

/-- The Gauss–Manin connection induced by parameter differentiation on this chart. -/
def chartConnection : PeriodSubquotient.Connection K deRhamH1 := connection K A

local instance : Algebra.FormallyEtale A (FractionRing A) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)

/-- The Weierstrass primitive is regular on the chart and differentiates to
the Picard–Fuchs expression there, before passing to the function field. -/
theorem chart_exact :
    picardFuchs t (param K A) inverseY = fiber K A (primitiveNumerator t x * inverseY ^ 3) := by
  let F := FractionRing A
  let ι := algebraMap A F
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  let dt := liftEtale F (param K A)
  let dx := liftEtale F ((fiber K A).restrictScalars ℤ)
  have ht (a : A) : dt (ι a) = ι (param K A a) := liftEtale_algebraMap _ _ _
  have hx (a : A) : dx (ι a) = ι (fiber K A a) := liftEtale_algebraMap _ _ _
  have hy : ι Y ^ 2 = 4 * ι x ^ 3 + (ι x + ι t) ^ 2 := by
    simpa only [map_pow, map_add, map_mul, map_ofNat] using congrArg ι square_Y
  have hi : ι Y * ι inverseY = 1 := by rw [← map_mul, Y_mul_inverse, map_one]
  have hn : ι Y ≠ 0 := fun h ↦ by rw [h, zero_mul] at hi; exact zero_ne_one hi
  have hv : ι inverseY = (ι Y)⁻¹ := eq_inv_of_mul_eq_one_right hi
  have dt_t : dt (ι t) = 1 := by rw [ht]; simp [t, rationalParameter_X]
  have dx_t : dx (ι t) = 0 := by rw [hx]; simp [t]
  have dt_x : dt (ι x) = 0 := by rw [ht]; simp [x]
  have dx_x : dx (ι x) = 1 := by rw [hx]; simp [x]
  have e := picardFuchs_exact dt dx hy hn dt_t dt_x dx_t dx_x
  apply IsFractionRing.injective A F
  change ι _ = ι _
  simp only [picardFuchs, map_sub, map_add, map_mul, map_ofNat, map_one, ← ht, ← hx,
    map_pow, hv, primitiveNumerator, div_eq_mul_inv, inv_pow] at e ⊢
  exact e

private def classMap : A →ₗ[K] deRhamH1 :=
  (KaehlerDifferential.D K A).toLinearMap.range.mkQ.comp
    ((formEquiv K A).symm.restrictScalars K).toLinearMap

/-- The invariant class satisfies the scalar Picard–Fuchs equation in the
first relative de Rham cohomology of this smooth affine chart. -/
theorem class_picardFuchs :
    (RatFunc.X * (1 - 27 * RatFunc.X) : K) • chartConnection.deriv (chartConnection.deriv invariantClass) +
      (1 - 54 * RatFunc.X : K) • chartConnection.deriv invariantClass - (6 : K) • invariantClass = 0 := by
  have he := congrArg classMap chart_exact
  change classMap (picardFuchs t (param K A) inverseY) =
    classOf K A (fiber K A (primitiveNumerator t x * inverseY ^ 3)) at he
  rw [classOf_fiber] at he
  change _ • (connection K A).deriv ((connection K A).deriv (classOf K A inverseY)) +
    _ • (connection K A).deriv (classOf K A inverseY) - _ • classOf K A inverseY = 0
  simp only [connection_classOf]
  change _ • classMap _ + _ • classMap _ - _ • classMap _ = 0
  simp only [← classMap.map_smul, ← classMap.map_add, ← classMap.map_sub]
  convert he using 2
  simp only [picardFuchs, Algebra.smul_def, t, map_mul, map_sub, map_one, map_ofNat]

open AlgebraicGeometry CategoryTheory WeierstrassProjectiveClosure in
/-- The étale differential chart embeds in the proper projective closure of
the same Weierstrass equation. -/
def chartInProjectiveModel :
    Spec (.of A) ⟶ projectiveModel (curve (RatFunc.X : K)) :=
  Spec.map chartEquiv.toRingEquiv.toCommRingCatIso.inv ≫
    Spec.map (CommRingCat.ofHom (algebraMap W.CoordinateRing
      (Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative)))) ≫
    (planeMap (curve (RatFunc.X : K))).toImage

open AlgebraicGeometry CategoryTheory WeierstrassProjectiveClosure in
theorem projective_chart :
    IsOpenImmersion chartInProjectiveModel ∧ IsProper (toBase (curve (RatFunc.X : K))) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (P : Fin 3 → L), P ≠ 0 →
        ((curve (RatFunc.X : K)).map (algebraMap K L)).toProjective.Equation P →
        ((curve (RatFunc.X : K)).map (algebraMap K L)).toProjective.Nonsingular P := by
  refine ⟨?_, inferInstance, ?_⟩
  · unfold chartInProjectiveModel
    infer_instance
  · intro L _ _ P hn he
    exact projective_nonsingular _ _ _ hn he

end
end BinomialPowerSums.DixonElliptic.Affine
