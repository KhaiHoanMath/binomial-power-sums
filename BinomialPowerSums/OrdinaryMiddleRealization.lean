import BinomialPowerSums.OrdinaryMiddleSeries
import BinomialPowerSums.OrdinaryMiddleModel
import BinomialPowerSums.MiddleDescentDixon
import BinomialPowerSums.FranelSeedOrder
import BinomialPowerSums.DoubleLaurentResidue


/-! # Rational pullback and the elliptic residue

Formal residue in the fiber variable commutes with substitution of a
rational-parameter power series. This gives the full ordinary cubic
period on the pulled-back Dixon kernel, coefficient by coefficient.
-/
namespace BinomialPowerSums.Franel.DixonPullback.Formal
open PowerSeries DixonElliptic
open scoped PowerSeries LaurentSeries
noncomputable section
abbrev L := FormalResidue.L
abbrev Double := FormalResidue.Double
local notation "S" => PowerSeries ℚ

def scalarSeries : S →+* PowerSeries L := PowerSeries.map (HahnSeries.C : ℚ →+* L)

theorem scalarSeries_laurent (f : S) :
    FormalResidue.scalarLaurent (HahnSeries.ofPowerSeries ℤ ℚ f)=
      HahnSeries.ofPowerSeries ℤ L (scalarSeries f) := by
  ext n
  rw [FormalResidue.scalarLaurent_coeff]
  cases n with
  | ofNat n => simp [scalarSeries]
  | negSucc n => simp [PowerSeries.coeff_coe]

def residueSeries (f : PowerSeries L) : S :=
  mk fun n => (coeff n f).coeff (-1)

theorem residue_powerSeries (f : PowerSeries L) :
    FormalResidue.residue (HahnSeries.ofPowerSeries ℤ L f)=
      HahnSeries.ofPowerSeries ℤ ℚ (residueSeries f) := by
  ext n
  rw [FormalResidue.residue_coeff]
  cases n with
  | ofNat n => simp [residueSeries]
  | negSucc n => simp [PowerSeries.coeff_coe]

theorem scalarSeries_hasSubst {q : S} (hq : HasSubst q) :
    HasSubst (scalarSeries q) := by
  apply HasSubst.of_constantCoeff_zero
  have hc : constantCoeff q=0 := by
    exact isNilpotent_iff_eq_zero.mp hq
  change constantCoeff (scalarSeries q)=0
  rw [← coeff_zero_eq_constantCoeff_apply,scalarSeries,coeff_map,
    coeff_zero_eq_constantCoeff_apply,hc,map_zero]

/-- A rational scalar substitution commutes with the coefficientwise
fiber residue. The substitution may be ramified at the origin. -/
theorem residueSeries_subst {q : S} (hq : HasSubst q) (f : PowerSeries L) :
    residueSeries (subst (scalarSeries q) f)=subst q (residueSeries f) := by
  ext n
  rw [residueSeries,coeff_mk,coeff_subst' (scalarSeries_hasSubst hq),coeff_subst' hq]
  have hfin := coeff_subst_finite' (scalarSeries_hasSubst hq) f n
  change (HahnSeries.coeff.addMonoidHom (-1 : ℤ)) (∑ᶠ k : ℕ, coeff k f • coeff n (scalarSeries q ^ k)) = _
  rw [(HahnSeries.coeff.addMonoidHom (-1 : ℤ)).map_finsum hfin]
  apply finsum_congr
  intro k
  rw [← map_pow,scalarSeries,coeff_map]
  simp only [HahnSeries.coeff.addMonoidHom_apply,smul_eq_mul,residueSeries,coeff_mk]
  rw [mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  simp [smul_eq_mul,mul_comm]

/-- Before passing to Laurent series, the original toric substitution
already has nonnegative parameter exponents. -/
def rawSubstitute : Surface →+* PowerSeries L :=
  (rescale FormalResidue.x₀⁻¹).comp
    ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp FormalResidue.transpose)

theorem raw_X : rawSubstitute (X : Surface)=C FormalResidue.x₀ := by
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
  simpa only [FormalResidue.substitute,rawSubstitute,RingHom.comp_apply,
    PowerSeries.coe_C,FormalResidue.x] using FormalResidue.substitute_X

theorem raw_parameter : rawSubstitute ((X : Surface)*C (X : Inner))=X := by
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
  simpa only [FormalResidue.substitute,rawSubstitute,RingHom.comp_apply,
    PowerSeries.coe_X,FormalResidue.t] using FormalResidue.substitute_parameter

def substitute : Surface →+* Double :=
  (HahnSeries.ofPowerSeries ℤ L).comp
    ((substAlgHom (scalarSeries_hasSubst parameter_hasSubst)).toRingHom.comp rawSubstitute)

theorem substitute_X : substitute (X : Surface)=FormalResidue.x := by
  simp only [substitute,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
    raw_X,coe_substAlgHom,subst_C]
  exact PowerSeries.coe_C _

theorem substitute_parameter : substitute ((X : Surface)*C (X : Inner))=
    FormalResidue.scalarLaurent (HahnSeries.ofPowerSeries ℤ ℚ parameter) := by
  rw [substitute,RingHom.comp_apply,RingHom.comp_apply,raw_parameter]
  change HahnSeries.ofPowerSeries ℤ L ((substAlgHom _) X)=_
  rw [substAlgHom_X,scalarSeries_laurent]

theorem raw_residue (f : Surface) :
    residueSeries (rawSubstitute f*C FormalResidue.x₀⁻¹)=diagonal f := by
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
  rw [← residue_powerSeries,map_mul]
  simpa only [PowerSeries.coe_C,FormalResidue.substitute,rawSubstitute,
    RingHom.comp_apply] using FormalResidue.residue_substitute f

theorem residue_substitute (f : Surface) :
    FormalResidue.residue (substitute f*HahnSeries.C FormalResidue.x₀⁻¹)=
      HahnSeries.ofPowerSeries ℤ ℚ (subst parameter (diagonal f)) := by
  have he : substitute f*HahnSeries.C FormalResidue.x₀⁻¹=
      HahnSeries.ofPowerSeries ℤ L
        (subst (scalarSeries parameter) (rawSubstitute f*C FormalResidue.x₀⁻¹)) := by
    rw [← coe_substAlgHom (scalarSeries_hasSubst parameter_hasSubst),map_mul,map_mul]
    congr 1
    rw [coe_substAlgHom,subst_C]
    exact (PowerSeries.coe_C _).symm
  rw [he,residue_powerSeries,residueSeries_subst parameter_hasSubst,raw_residue]

/-- The normalized pullback kernel has precisely the ordinary cubic
series as its fiber residue. -/
theorem ordinary_period :
    FormalResidue.residue
      (FormalResidue.scalarLaurent (HahnSeries.ofPowerSeries ℤ ℚ gauge)*
        (substitute periodKernel*HahnSeries.C FormalResidue.x₀⁻¹))=
      HahnSeries.ofPowerSeries ℤ ℚ primarySeries := by
  rw [FormalResidue.residue_scalar,residue_substitute,← map_mul,
    diagonal_periodKernel,ordinary_cubic_eq_pulled_dixon]
  rfl

end
end BinomialPowerSums.Franel.DixonPullback.Formal


/-! # The horizontal ordinary cubic residue on its elliptic chart

The explicit pulled-back formal point defines a residue functional on
regular functions times dx. Fiber residue kills relative exact forms,
and parameter differentiation commutes with this functional. The
normalized regular invariant differential pairs to the full Franel series.
-/
namespace BinomialPowerSums.Franel.DixonPullback.Period
open PowerSeries DixonElliptic EtaleCurveDeRham RelativePeriodAlgebra
open DixonElliptic.FormalResidue
open scoped PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
attribute [local instance] RelativePeriodAlgebra.rationalParameter
abbrev K := Chart.K
abbrev A := Chart.A
abbrev L := FormalResidue.L
abbrev Double := FormalResidue.Double
abbrev x := FormalResidue.x
abbrev x₀ := FormalResidue.x₀
abbrev scalars := FormalResidue.scalars
abbrev residue := FormalResidue.residue
abbrev fiberDerivative := FormalResidue.fiberDerivative
abbrev parameterValue : Double := scalars rationalParameter

theorem rationalGauge_laurent :
    algebraMap K L rationalGauge=HahnSeries.ofPowerSeries ℤ ℚ gauge := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) gauge_unit
  simp only [map_mul,map_sub,map_one,map_ofNat,PowerSeries.coe_X] at h
  simp only [rationalGauge,map_inv₀,map_sub,map_one,map_mul,map_ofNat,RatFunc.coe_X]
  exact inv_eq_of_mul_eq_one_right h

theorem rationalParameter_laurent :
    algebraMap K L rationalParameter=HahnSeries.ofPowerSeries ℤ ℚ parameter := by
  simp only [rationalParameter,parameter,map_mul,map_pow,rationalGauge_laurent,
    RatFunc.coe_X,PowerSeries.coe_X]

theorem scalars_parameter :
    scalars rationalParameter=FormalResidue.scalarLaurent
      (HahnSeries.ofPowerSeries ℤ ℚ parameter) := by
  exact congrArg FormalResidue.scalarLaurent rationalParameter_laurent

local instance : Algebra (Polynomial K) Double :=
  (Polynomial.eval₂RingHom scalars x).toAlgebra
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

private theorem substitution_product : x * Formal.substitute (PowerSeries.C (PowerSeries.X : Inner)) = parameterValue := by
  change FormalResidue.x * Formal.substitute (PowerSeries.C (PowerSeries.X : Inner)) = _
  rw [← Formal.substitute_X, ← map_mul, Formal.substitute_parameter]
  exact scalars_parameter.symm

private theorem formal_equation :
    (Formal.substitute ordinate) ^ 2 + x * Formal.substitute ordinate + parameterValue * Formal.substitute ordinate = x ^ 3 := by
  simpa only [map_add, map_pow, map_mul, Formal.substitute_X, substitution_product] using
    congrArg Formal.substitute ordinate_eq

private theorem denominator_kernel :
    (2 * Formal.substitute ordinate + x + parameterValue) * Formal.substitute periodKernel = x := by
  simpa only [map_add, map_mul, map_ofNat, Formal.substitute_X, substitution_product] using
    congrArg Formal.substitute ordinate_kernel

private theorem x_ne : x ≠ 0 := by simp [x, FormalResidue.x, FormalResidue.x₀]

private theorem denominator_ne : 2 * Formal.substitute ordinate + x + parameterValue ≠ 0 := by
  intro h
  exact x_ne (by rw [← denominator_kernel, h, zero_mul])

private theorem algebra_x : algebraMap (Polynomial K) Double Polynomial.X = x :=
  Polynomial.eval₂_X ..

private theorem algebra_C (a : K) : algebraMap (Polynomial K) Double (Polynomial.C a) = scalars a :=
  Polynomial.eval₂_C ..

private theorem branch_maps : Chart.chart.HasMap (Formal.substitute ordinate) := by
  constructor
  · change Polynomial.aeval _ Chart.W.polynomial = 0
    simp only [WeierstrassCurve.Affine.polynomial, Chart.W, curve, map_sub, map_add, map_mul,
      map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, map_zero, one_mul,
      zero_mul, add_zero, algebra_x, algebra_C]
    linear_combination formal_equation
  · change IsUnit (Polynomial.aeval _ Chart.W.polynomial.derivative)
    have ep : Chart.W.polynomial.derivative = 2 * Polynomial.X +
        Polynomial.C (Polynomial.X + Polynomial.C rationalParameter) := by
      simp only [WeierstrassCurve.Affine.polynomial, Polynomial.derivative_sub, Polynomial.derivative_add,
        Polynomial.derivative_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X, Chart.W, curve, map_one, one_mul, mul_one, zero_mul, zero_add, sub_zero]
      norm_num [map_natCast]
      exact map_ofNat Polynomial.C 2
    rw [ep]
    apply (isUnit_iff_ne_zero (G₀ := Double)).2
    simpa only [map_add, map_mul, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C, algebra_x,
      algebra_C, ← add_assoc] using denominator_ne

/-- Evaluation on the formal point, with a fixed branch of the invariant differential. -/
def evaluate : A →ₐ[Polynomial K] Double := Chart.chart.lift (Formal.substitute ordinate) branch_maps

@[simp] theorem evaluate_x : evaluate Chart.x = x := (evaluate.commutes _).trans algebra_x

@[simp] theorem evaluate_t : evaluate Chart.t = parameterValue := by
  change evaluate (algebraMap K A rationalParameter) = _
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) A, evaluate.commutes]
  exact algebra_C _

private theorem evaluate_y : evaluate Chart.y = Formal.substitute ordinate := Chart.chart.lift_X _ _

private theorem evaluate_Y : evaluate Chart.Y = 2 * Formal.substitute ordinate + x + parameterValue := by
  simp only [Chart.Y, map_add, map_mul, map_ofNat, evaluate_y, evaluate_x, evaluate_t]

theorem evaluate_inverseY : evaluate Chart.inverseY = Formal.substitute periodKernel * HahnSeries.C x₀⁻¹ := by
  have h := congrArg evaluate Chart.Y_mul_inverse
  simp only [map_mul, map_one, evaluate_Y] at h
  apply mul_left_cancel₀ denominator_ne
  rw [h, ← mul_assoc, denominator_kernel]
  change 1 = HahnSeries.C x₀ * HahnSeries.C x₀⁻¹
  rw [← map_mul, mul_inv_cancel₀ (HahnSeries.single_ne_zero one_ne_zero), map_one]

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
      change fiberDerivative (evaluate Chart.x) = evaluate (fiber K A (EtaleCurveDeRham.x K A))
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
    outerDerivative (scalars k) = scalars (RelativePeriodAlgebra.rationalParameter.deriv k) := by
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
      change outerDerivative (evaluate Chart.x) = evaluate (param K A (EtaleCurveDeRham.x K A))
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


/-- The coefficient of the normalized invariant differential. -/
def normalizedCoefficient : A := algebraMap K A rationalGauge*Chart.inverseY

theorem normalized_period :
    linearResidue normalizedCoefficient=HahnSeries.ofPowerSeries ℤ ℚ primarySeries := by
  change residue (evaluate (algebraMap K A rationalGauge*Chart.inverseY))=_
  rw [map_mul,evaluate_scalar,evaluate_inverseY]
  have h : scalars rationalGauge=scalarLaurent (HahnSeries.ofPowerSeries ℤ ℚ gauge) :=
    congrArg scalarLaurent rationalGauge_laurent
  rw [h]
  exact Formal.ordinary_period

/-- This is the actual parameter connection, not a transported action. -/
theorem linearResidue_horizontal :
    (functionConnection K A).Horizontal CentralBinomialGeometry.expansionConnection
      linearResidue := by
  intro a
  change residue (evaluate (param K A a))=
    CentralBinomialGeometry.expansionDerivative (residue (evaluate a))
  rw [← evaluate_param,residue_outer]

/-- The period annihilates the kernel of the canonical affine
de Rham hypercohomology class map. -/
theorem linearResidue_factors :
    LinearMap.ker (MiddleDescent.Etale.affineClass A) ≤ LinearMap.ker linearResidue := by
  intro a h
  obtain ⟨b,rfl⟩ := MiddleDescent.Etale.exact_of_zero A a h
  change residue (evaluate (fiber K A b))=0
  rw [← evaluate_fiber]
  exact FormalResidue.residue_fiberDerivative _

end
end BinomialPowerSums.Franel.DixonPullback.Period


/-! # A minimal smooth projective realization of the ordinary cubic

The normalized invariant differential on the pulled Dixon cubic has the
ordinary Franel generating series as a horizontal period. Its least
order-two module is a subquotient of actual degree-one de Rham
hypercohomology with the Katz–Oda connection. The general degree-zero
obstruction proves sharp minimality among all smooth realizations.
-/
namespace BinomialPowerSums.Franel.DixonPullback
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential
open DixonElliptic DixonElliptic.ProjectiveModel SchemeForms UniversalExterior
open RelativePeriodAlgebra PeriodSubquotient DifferentialBound ParameterCotangent
noncomputable section
attribute [local instance] RelativePeriodAlgebra.rationalParameter HasDerivedCategory.standard ordinary_smooth
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
local notation "K" => RatFunc ℚ
local notation "T" => rationalParameter
local notation "F" => primarySeries


local notation "p" => ordinaryStructure
local notation "j" => Chart.chartInSmoothProper

def normalizedInvariantForm : (omegaSheaf p).obj.obj (op ⊤) :=
  rationalGauge • ordinaryInvariantForm

theorem normalizedInvariantForm_etale :
    (omegaSheaf p).obj.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op
      normalizedInvariantForm =
      regularize p (j ''ᵁ ⊤) (pullOne (chartCoordinates p j Chart.etaleChart_over)
        (Period.normalizedCoefficient • D K Chart.A Chart.x)) := by
  unfold normalizedInvariantForm ordinaryInvariantForm
  rw [map_smul,Chart.properInvariantForm_etale]
  have hs : rationalGauge • (Chart.inverseY • D K Chart.A Chart.x)=
      Period.normalizedCoefficient • D K Chart.A Chart.x := by
    change rationalGauge • (Chart.inverseY • D K Chart.A Chart.x)=
      (algebraMap K Chart.A rationalGauge*Chart.inverseY) • D K Chart.A Chart.x
    rw [mul_smul,algebraMap_smul]
  rw [← hs, (pullOne (chartCoordinates p j Chart.etaleChart_over)).map_smul,
    (regularize p (j ''ᵁ ⊤)).hom.map_smul]


/-- A direct realization in the proper curve's de Rham group for any
least operator of the ordinary cubic series. -/
theorem ordinary_cubic_in_proper_H1 {M : Fin (2+1) → K}
    (hm : RationalOperatorAnnihilates M F) (hl : M (Fin.last 2) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (toBase T) 1) :=
  MiddleDescent.Etale.period_of_regular Chart.A (toBase T) Chart.chartInSmoothProper Chart.etaleChart_over
    (higherSheaf_isZero T parameter_discriminant_ne_zero 2 le_rfl)
    Period.normalizedCoefficient normalizedInvariantForm
    normalizedInvariantForm_etale Period.linearResidue Period.linearResidue_horizontal
    Period.linearResidue_factors Period.normalized_period cubic_seed_least_differential_order hm hl

theorem ordinary_cubic_projective_least {M : Fin (2+1) → K}
    (hm : RationalOperatorAnnihilates M F) (hl : M (Fin.last 2) ≠ 0) :
    let D := scalarOperatorConnection (differentialCoefficients M)
    ProjectiveDegree (3-2) D ∧ IsLeast {n | SmoothDegree n D} (3-2) := by
  have hp := ordinary_projective.subquotient (ordinary_cubic_in_proper_H1 hm hl)
  refine ⟨hp,hp.smooth,fun _ h => ?_⟩
  exact MiddleDescent.positive_degree (r := 3) (u := fun n => (ordinary 3 n : ℚ)) le_rfl (by simp)
    cubic_seed_least_differential_order hm hl h

/-- Existence, order, rank, actual realization and sharp minimal degree. -/
theorem ordinary_three_projective_minimal :
    IsLeast {d | HasRationalOrderAtMost d F} 2 ∧
    ∃ M : Fin (2+1) → K, M (Fin.last 2) = 1 ∧ RationalOperatorAnnihilates M F ∧
      Module.finrank K ((ℕ →₀ K) ⧸ (differentialRightProduct (differentialCoefficients M)).range) = 2 ∧
      let D := scalarOperatorConnection (differentialCoefficients M)
      D.IsSubquotientOf (gaussManinConnection (toBase T) 1) ∧
      ProjectiveDegree (3-2) D ∧ IsLeast {n | SmoothDegree n D} (3-2) := by
  obtain ⟨M,⟨hl,hm⟩,_⟩ := existsUnique_monic_of_least cubic_seed_least_differential_order
  have hn : M (Fin.last 2) ≠ 0 := by rw [hl]; exact one_ne_zero
  exact ⟨cubic_seed_least_differential_order, M, hl, hm,
    finrank_minimalOperatorQuotient cubic_seed_least_differential_order hm hn,
    ordinary_cubic_in_proper_H1 hm hn, ordinary_cubic_projective_least hm hn⟩

end
end BinomialPowerSums.Franel.DixonPullback
