import BinomialPowerSums.DixonEllipticDeRham
import BinomialPowerSums.DoubleLaurentResidue

/-! # Residue pairing for the elliptic de Rham class

The formal branch gives an algebra map from the elliptic chart to ℚ((x))((t)).
Taking the x-residue kills exact relative forms. The invariant class pairs to
the full alternating cubic power series under this functional.
-/
namespace BinomialPowerSums.DixonElliptic.FormalResidue

open EtaleCurveDeRham RelativePeriodAlgebra
open scoped PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
attribute [local instance] rationalParameter

abbrev K := Affine.K
abbrev A := Affine.A

def scalars : K →+* Double := scalarLaurent.comp (algebraMap K L)

private theorem scalars_t : scalars RatFunc.X = t := by
  change scalarLaurent ((RatFunc.X : K) : L) = t
  rw [RatFunc.coe_X]
  apply HahnSeries.ext
  funext i
  rw [scalarLaurent_coeff]
  by_cases hi : i = 1 <;> simp [t, hi]

local instance : Algebra (Polynomial K) Double := (Polynomial.eval₂RingHom scalars x).toAlgebra

private def ordinate : Surface := Classical.choose periodKernel_on_curve

private theorem ordinate_eq :
    ordinate ^ 2 + (PowerSeries.X : Surface) * ordinate +
      (PowerSeries.X * PowerSeries.C (PowerSeries.X : Inner)) * ordinate = PowerSeries.X ^ 3 := by
  have h := (Classical.choose_spec periodKernel_on_curve).1
  simpa [WeierstrassCurve.Affine.equation_iff, ordinate, curve] using h

private theorem ordinate_kernel :
    (2 * ordinate + PowerSeries.X + PowerSeries.X * PowerSeries.C (PowerSeries.X : Inner)) *
      periodKernel = PowerSeries.X :=
  (Classical.choose_spec periodKernel_on_curve).2

private theorem substitution_product : x * substitute (PowerSeries.C (PowerSeries.X : Inner)) = t := by
  rw [← substitute_X, ← map_mul, substitute_parameter]

private theorem formal_equation :
    (substitute ordinate) ^ 2 + x * substitute ordinate + t * substitute ordinate = x ^ 3 := by
  simpa only [map_add, map_pow, map_mul, substitute_X, substitution_product] using
    congrArg substitute ordinate_eq

private theorem denominator_kernel :
    (2 * substitute ordinate + x + t) * substitute periodKernel = x := by
  simpa only [map_add, map_mul, map_ofNat, substitute_X, substitution_product] using
    congrArg substitute ordinate_kernel

private theorem x_ne : x ≠ 0 := by simp [x, x₀]

private theorem denominator_ne : 2 * substitute ordinate + x + t ≠ 0 := by
  intro h
  exact x_ne (by rw [← denominator_kernel, h, zero_mul])

private theorem algebra_x : algebraMap (Polynomial K) Double Polynomial.X = x :=
  Polynomial.eval₂_X ..

private theorem algebra_C (a : K) : algebraMap (Polynomial K) Double (Polynomial.C a) = scalars a :=
  Polynomial.eval₂_C ..

private theorem branch_maps : Affine.chart.HasMap (substitute ordinate) := by
  constructor
  · change Polynomial.aeval _ Affine.W.polynomial = 0
    simp only [WeierstrassCurve.Affine.polynomial, Affine.W, curve, map_sub, map_add, map_mul,
      map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, map_zero, one_mul,
      zero_mul, add_zero, algebra_x, algebra_C, scalars_t]
    linear_combination formal_equation
  · change IsUnit (Polynomial.aeval _ Affine.W.polynomial.derivative)
    have ep : Affine.W.polynomial.derivative = 2 * Polynomial.X +
        Polynomial.C (Polynomial.X + Polynomial.C RatFunc.X) := by
      simp only [WeierstrassCurve.Affine.polynomial, Polynomial.derivative_sub, Polynomial.derivative_add,
        Polynomial.derivative_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X, Affine.W, curve, map_one, one_mul, mul_one, zero_mul, zero_add, sub_zero]
      norm_num [map_natCast]
      exact map_ofNat Polynomial.C 2
    rw [ep]
    apply (isUnit_iff_ne_zero (G₀ := Double)).2
    simpa only [map_add, map_mul, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C, algebra_x,
      algebra_C, scalars_t, ← add_assoc] using denominator_ne

/-- Evaluation on the formal point, with a fixed branch of the invariant differential. -/
def evaluate : A →ₐ[Polynomial K] Double := Affine.chart.lift (substitute ordinate) branch_maps

@[simp] theorem evaluate_x : evaluate Affine.x = x := (evaluate.commutes _).trans algebra_x

@[simp] theorem evaluate_t : evaluate Affine.t = t := by
  change evaluate (algebraMap K A RatFunc.X) = _
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) A, evaluate.commutes]
  exact (algebra_C _).trans scalars_t

private theorem evaluate_y : evaluate Affine.y = substitute ordinate := Affine.chart.lift_X _ _

private theorem evaluate_Y : evaluate Affine.Y = 2 * substitute ordinate + x + t := by
  simp only [Affine.Y, map_add, map_mul, map_ofNat, evaluate_y, evaluate_x, evaluate_t]

theorem evaluate_inverseY : evaluate Affine.inverseY = substitute periodKernel * HahnSeries.C x₀⁻¹ := by
  have h := congrArg evaluate Affine.Y_mul_inverse
  simp only [map_mul, map_one, evaluate_Y] at h
  apply mul_left_cancel₀ denominator_ne
  rw [h, ← mul_assoc, denominator_kernel]
  change 1 = HahnSeries.C x₀ * HahnSeries.C x₀⁻¹
  rw [← map_mul, mul_inv_cancel₀ (HahnSeries.single_ne_zero one_ne_zero), map_one]

theorem period_residue : residue (evaluate Affine.inverseY) =
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ)) := by
  rw [evaluate_inverseY, residue_substitute, diagonal_periodKernel]

private theorem evaluate_scalar (a : K) : evaluate (algebraMap K A a) = scalars a := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) A, evaluate.commutes]
  exact algebra_C a

local instance : Algebra A Double := evaluate.toRingHom.toAlgebra
local instance : IsScalarTower ℤ A Double where
  smul_assoc n a b := by
    change evaluate (n • a) * b = n • (evaluate a * b)
    simp only [zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
local instance : IsScalarTower ℤ (Polynomial K) Double where
  smul_assoc n p b := by
    change (algebraMap (Polynomial K) Double) (n • p) * b = n • ((algebraMap (Polynomial K) Double) p * b)
    simp only [zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
local instance : IsScalarTower (Polynomial K) A Double :=
  IsScalarTower.of_algebraMap_eq fun p ↦ (evaluate.commutes p).symm

/-- Fiber differentiation commutes with evaluation on the formal branch. -/
theorem evaluate_fiber (a : A) : fiberDerivative (evaluate a) = evaluate (fiber K A a) := by
  let u := fiberDerivative.compAlgebraMap A
  let v := (Algebra.linearMap A Double).compDer ((fiber K A).restrictScalars ℤ)
  have huv : u = v := by
    apply etale_derivation_ext (A := Polynomial K) A
    intro p
    let f := u.compAlgebraMap (Polynomial K)
    let g := v.compAlgebraMap (Polynomial K)
    change f p = g p
    have hx : f Polynomial.X = g Polynomial.X := by
      change fiberDerivative (evaluate Affine.x) = evaluate (fiber K A (EtaleCurveDeRham.x K A))
      rw [evaluate_x, fiberDerivative_x, fiber_x, map_one]
    have hc (k : K) : f (Polynomial.C k) = g (Polynomial.C k) := by
      change fiberDerivative (evaluate (algebraMap K A k)) = evaluate (fiber K A (algebraMap K A k))
      rw [evaluate_scalar, Derivation.map_algebraMap, map_zero]
      exact fiberDerivative_scalarLaurent _
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n k =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz, Derivation.leibniz, hc,
        Derivation.leibniz_pow, Derivation.leibniz_pow, hx]
  exact Derivation.congr_fun huv a

/-- Residue of a(x) dx on the elliptic double cover, allowing a rational parameter coefficient. -/
def linearResidue : A →ₗ[K] L where
  toFun a := residue (evaluate a)
  map_add' a b := by ext n; simp [residue]
  map_smul' k a := by
    rw [Algebra.smul_def, map_mul, evaluate_scalar, Algebra.smul_def]
    exact residue_scalar _ _

private def formResidue : KaehlerDifferential K A →ₗ[K] L :=
  linearResidue.comp ((formEquiv K A).restrictScalars K).toLinearMap

/-- Integration by formal residue descends to the actual relative de Rham quotient. -/
def pairing : Affine.deRhamH1 →ₗ[K] L :=
  (KaehlerDifferential.D K A).toLinearMap.range.liftQ formResidue (by
    rintro _ ⟨a,rfl⟩
    change linearResidue (formEquiv K A (KaehlerDifferential.D K A a)) = 0
    rw [formEquiv_D]
    change residue (evaluate (fiber K A a)) = 0
    rw [← evaluate_fiber, residue_fiberDerivative])

@[simp] theorem pairing_classOf (a : A) : pairing (classOf K A a) = residue (evaluate a) := by
  change linearResidue ((formEquiv K A) ((formEquiv K A).symm a)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The invariant differential on the Weierstrass chart pairs to Dixon's full power series. -/
theorem pairing_invariantClass : pairing Affine.invariantClass =
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ)) := by
  exact (pairing_classOf _).trans period_residue

open FactorCriterion in
/-- Every rational tail representative for a least alternating cubic recurrence
is a polynomial plus a rational multiple of the de Rham residue pairing. -/
theorem minimal_alternating_three_pairing {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating 3 n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating 3 n : ℂ))) (u : ℕ → ℚ)
    (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ (p : Polynomial ℚ) (c : ℚ), HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) =
      HahnSeries.ofPowerSeries ℤ ℚ (p : Inner) + HahnSeries.C c * pairing Affine.invariantClass := by
  obtain ⟨p, c, h⟩ := minimal_alternating_three_period Q hl hm hf u hu
  refine ⟨p, c, ?_⟩
  rw [h, map_add, map_mul, pairing_invariantClass, diagonal_periodKernel]
  simp

local instance : IsScalarTower ℤ L⟦X⟧ Double where
  smul_assoc n a z := by
    change (algebraMap L⟦X⟧ Double) (n • a) * z = n • ((algebraMap L⟦X⟧ Double) a * z)
    simp only [zsmul_eq_mul, map_mul, map_intCast, mul_assoc]

local instance : Algebra.FormallyEtale L⟦X⟧ Double :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors L⟦X⟧)

/-- Differentiation in the parameter of the iterated Laurent expansion. -/
def outerDerivative : Derivation ℤ Double Double :=
  liftEtale Double ((PowerSeries.derivative L).restrictScalars ℤ)

private theorem coeff_outerDerivative (f : Double) (n : ℤ) :
    (outerDerivative f).coeff n = ((n : L) + 1) * f.coeff (n+1) := by
  have e : outerDerivative f = LaurentSeries.derivative L f :=
    CentralBinomialGeometry.eq_laurentDerivative_of_powerSeries outerDerivative
      (fun g ↦ liftEtale_algebraMap Double ((PowerSeries.derivative L).restrictScalars ℤ) g) f
  rw [e]
  simp [zsmul_eq_mul]

private theorem outer_scalar (z : L) :
    outerDerivative (scalarLaurent z) = scalarLaurent (CentralBinomialGeometry.expansionDerivative z) := by
  apply HahnSeries.ext
  funext i
  rw [coeff_outerDerivative, scalarLaurent_coeff, scalarLaurent_coeff,
    CentralBinomialGeometry.coeff_expansionDerivative, map_mul, map_add, map_intCast, map_one]

private theorem outer_x : outerDerivative x = 0 := by
  apply HahnSeries.ext
  funext i
  rw [coeff_outerDerivative]
  by_cases h : i+1=0
  · have hi : i = -1 := by omega
    subst i
    simp
  · change ((i : L)+1)*(HahnSeries.single 0 x₀).coeff (i+1) = 0
    rw [HahnSeries.coeff_single_of_ne h, mul_zero]

private theorem residue_outer (f : Double) :
    residue (outerDerivative f) = CentralBinomialGeometry.expansionDerivative (residue f) := by
  apply HahnSeries.ext
  funext i
  rw [residue_coeff, coeff_outerDerivative, CentralBinomialGeometry.coeff_expansionDerivative, residue_coeff]
  have es : (i : L) + 1 = HahnSeries.C ((i : ℚ) + 1) := by
    rw [map_add, map_intCast, map_one]
  rw [es, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem outer_scalars (k : K) :
    outerDerivative (scalars k) = scalars (rationalParameter.deriv k) := by
  change outerDerivative (scalarLaurent (algebraMap K L k)) = _
  rw [outer_scalar, CentralBinomialGeometry.expansionDerivative_rational]
  rfl

/-- Parameter differentiation commutes with evaluation on the same formal branch. -/
theorem evaluate_param (a : A) : outerDerivative (evaluate a) = evaluate (param K A a) := by
  let u := (outerDerivative).compAlgebraMap A
  let v := (Algebra.linearMap A Double).compDer (param K A)
  have huv : u = v := by
    apply etale_derivation_ext (A := Polynomial K) A
    intro p
    let f := u.compAlgebraMap (Polynomial K)
    let g := v.compAlgebraMap (Polynomial K)
    change f p = g p
    have hx : f Polynomial.X = g Polynomial.X := by
      change outerDerivative (evaluate Affine.x) = evaluate (param K A (EtaleCurveDeRham.x K A))
      rw [evaluate_x, outer_x, param_x, map_zero]
    have hc (k : K) : f (Polynomial.C k) = g (Polynomial.C k) := by
      change outerDerivative (evaluate (algebraMap K A k)) = evaluate (param K A (algebraMap K A k))
      rw [evaluate_scalar, outer_scalars, param_scalar, evaluate_scalar]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n k =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz, Derivation.leibniz, hc,
        Derivation.leibniz_pow, Derivation.leibniz_pow, hx]
  exact Derivation.congr_fun huv a

/-- The residue pairing intertwines the de Rham connection and Laurent differentiation. -/
theorem pairing_horizontal :
    (connection K A).Horizontal CentralBinomialGeometry.expansionConnection pairing := by
  intro v
  obtain ⟨ω, rfl⟩ := (KaehlerDifferential.D K A).toLinearMap.range.mkQ_surjective v
  obtain ⟨a, rfl⟩ := (formEquiv K A).symm.surjective ω
  change pairing ((connection K A).deriv (classOf K A a)) =
    CentralBinomialGeometry.expansionDerivative (pairing (classOf K A a))
  rw [connection_classOf, pairing_classOf, pairing_classOf, ← evaluate_param, residue_outer]

/-- The differential module of the alternating cubic series is a quotient of the
cyclic differential module of the invariant form in the affine chart's actual H¹. -/
theorem cyclic_invariantClass :
    ((connection K A).cyclic Affine.invariantClass).map pairing =
      CentralBinomialGeometry.expansionConnection.cyclic
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ))) := by
  rw [← pairing_invariantClass]
  exact PeriodSubquotient.cyclic_map _ _ _ pairing_horizontal _

end
end BinomialPowerSums.DixonElliptic.FormalResidue
