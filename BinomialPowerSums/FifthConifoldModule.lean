import BinomialPowerSums.FifthConifoldField
import BinomialPowerSums.FrobeniusVariationIndependence

/-!
# The fifth-power conifold over the original rational parameter field

The affine embedding sends `z` to `(x+1)/32`. Its compatible derivation
is `32 d/dx`, and the formal logarithm translation fixes that embedded
parameter field. The conifold solution therefore defines an actual
horizontal functional on the certified fifth-power scalar module.
-/

namespace BinomialPowerSums.FifthLocal.ConifoldModule

open Polynomial PowerSeries PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound RelativePeriodAlgebra ConifoldField
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "QK" => RatFunc ℚ
local instance : Differential Laurent := ⟨laurentD⟩
local instance : Differential Field := ⟨originalDerivative⟩
local instance : Invertible (1/32 : ℚ) := invertibleOfNonzero (by norm_num)

def affinePolynomial : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ :=
  Polynomial.algEquivCMulXAddC (1/32) (1/32)

def affineRational : QK ≃ₐ[ℚ] QK :=
  IsFractionRing.algEquivOfAlgEquiv affinePolynomial

theorem affine_polynomial_derivative (P : Polynomial ℚ) :
    (32 : Polynomial ℚ)*(affinePolynomial P).derivative = affinePolynomial P.derivative := by
  have hc : (32 : Polynomial ℚ)*Polynomial.C (1/32) = 1 := by
    calc
      (32 : Polynomial ℚ)*Polynomial.C (1/32) = Polynomial.C (32 : ℚ)*Polynomial.C (1/32) := by
        rw [map_ofNat]
      _ = Polynomial.C ((32 : ℚ)*(1/32)) := (map_mul _ _ _).symm
      _ = 1 := by norm_num
  simp only [affinePolynomial,Polynomial.algEquivCMulXAddC_apply,← Polynomial.comp_eq_aeval,
    Polynomial.derivative_comp,Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.derivative_C,Polynomial.derivative_X,zero_mul,zero_add,mul_one,add_zero]
  rw [← mul_assoc,hc,one_mul]

theorem affine_derivative (a : QK) :
    32*rationalParameter.deriv (affineRational a) =
      affineRational (rationalParameter.deriv a) := by
  let D : Derivation ℤ QK QK := (32 : QK) • rationalParameter.deriv
  have hp (P : Polynomial ℚ) : D (affineRational (algebraMap (Polynomial ℚ) QK P)) =
      affineRational (rationalParameter.deriv (algebraMap (Polynomial ℚ) QK P)) := by
    simp only [D,Derivation.smul_apply,smul_eq_mul,affineRational,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap,rationalParameter_algebraMap]
    have h := congrArg (algebraMap (Polynomial ℚ) QK) (affine_polynomial_derivative P)
    simpa only [map_mul,map_ofNat] using h
  change D (affineRational a) = affineRational (rationalParameter.deriv a)
  induction a using RatFunc.induction_on with
  | f P Q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,hp,map_mul,map_sub,map_pow,map_inv₀]

def baseMap : QK →+* Laurent :=
  QuarticJet.Frobenius.baseMap.comp affineRational.toRingHom

@[instance_reducible] def baseAlgebra : Algebra QK Laurent := baseMap.toAlgebra
@[instance_reducible] def logBaseAlgebra : Algebra QK Field :=
  (coefficient.comp baseMap).toAlgebra
attribute [local instance] baseAlgebra logBaseAlgebra

theorem baseMap_polynomial (P : Polynomial ℚ) :
    baseMap (algebraMap (Polynomial ℚ) QK P) =
      PrimeJet.emb ((P.map (Rat.castHom ℂ)).comp
        (Polynomial.C (1/32)*(Polynomial.X+1)) : PowerSeries ℂ) := by
  change QuarticJet.Frobenius.baseMap (affineRational (algebraMap (Polynomial ℚ) QK P)) = _
  rw [affineRational,
    IsFractionRing.algEquivOfAlgEquiv_algebraMap,QuarticJet.Frobenius.baseMap_polynomial]
  congr 1
  simp only [affinePolynomial,Polynomial.algEquivCMulXAddC_apply,← Polynomial.comp_eq_aeval,
    Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
  congr 2
  norm_num
  ring

theorem baseMap_derivative (a : QK) :
    32*laurentD (baseMap a) = baseMap (rationalParameter.deriv a) := by
  change 32*laurentD (QuarticJet.Frobenius.baseMap (affineRational a)) = _
  rw [QuarticJet.Frobenius.baseMap_derivative]
  change (32 : Laurent)*QuarticJet.Frobenius.baseMap (rationalParameter.deriv (affineRational a)) =
    QuarticJet.Frobenius.baseMap (affineRational (rationalParameter.deriv a))
  rw [← map_ofNat QuarticJet.Frobenius.baseMap 32,← map_mul,affine_derivative]

local instance : DifferentialAlgebra QK Field where
  deriv_algebraMap a := by
    change originalDerivative (coefficient (baseMap a)) = coefficient (baseMap (rationalParameter.deriv a))
    rw [originalDerivative,Derivation.smul_apply,smul_eq_mul,localDerivative,
      FormalLog.derivative_coefficient]
    change 32*coefficient (laurentD (baseMap a)) = _
    rw [← map_ofNat coefficient 32,← map_mul,baseMap_derivative]

def monodromy : Field ≃ₐ[QK] Field :=
  { ConifoldField.turn.toRingEquiv with
    commutes' := fun a => FormalLog.turn_coefficient Laurent (baseMap a) }

theorem monodromy_differential (y : Field) :
    originalDerivative (monodromy y) = monodromy (originalDerivative y) :=
  turn_original_differential y

theorem rationalOperator_action (y : Field) :
    (∑ i : Fin 5, algebraMap QK Field (FifthFrobenius.rationalOperator i)*
      (originalDerivative^[i.val]) y) = ordinaryEquation y := by
  apply Finset.sum_congr rfl
  intro i _
  have hpoly : (ordinaryPolynomials (K := ℚ) i).map (Rat.castHom ℂ) =
      ordinaryPolynomials (K := ℂ) i := by
    fin_cases i <;> simp [ordinaryPolynomials]
  have hc := congrArg coefficient (baseMap_polynomial (ordinaryPolynomials (K := ℚ) i))
  rw [hpoly] at hc
  exact congrArg (fun a : Field => a*(originalDerivative^[i.val]) y) hc

/-- An actual nontrivial length-two local block in the same fifth-power
scalar module, at `z=1/32`. -/
theorem conifold_long_block :
    (scalarOperatorConnection (differentialCoefficients FifthFrobenius.rationalOperator)).HasLongBlock
      monodromy 1 := by
  have hy : Finsupp.linearCombination QK
      (fun n => (Differential.deriv^[n]) ConifoldField.solution)
      (differentialCoefficients FifthFrobenius.rationalOperator) = 0 := by
    change Finsupp.linearCombination QK (fun n => (originalDerivative^[n]) ConifoldField.solution)
      (differentialCoefficients FifthFrobenius.rationalOperator) = 0
    simpa [differentialCoefficients,Algebra.smul_def] using
      (rationalOperator_action ConifoldField.solution).trans solution_ordinary_equation
  obtain ⟨f,hf,he⟩ := solution_on_scalarOperatorConnection hy
  refine ⟨f,hf,Submodule.Quotient.mk (Finsupp.single 0 (1 : QK)),?_,?_⟩
  · rw [he,Function.iterate_succ_apply',Function.iterate_one]
    exact second_variation
  · rw [he,Function.iterate_one]
    exact first_variation_ne_zero

abbrev ScalarModule := FrobeniusVariations.ScalarModule
  (differentialCoefficients FifthFrobenius.rationalOperator)
abbrev connection := scalarOperatorConnection
  (differentialCoefficients FifthFrobenius.rationalOperator)
abbrev Parameters := (solutionSpace : Submodule ℂ ((ℕ → ℂ) × (ℕ → ℂ)))
def identityClass : ScalarModule := Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))

private theorem solution_monomial {f : ScalarModule →ₗ[QK] Field}
    (hf : connection.IsSolution f) (n : ℕ) :
    f (Submodule.Quotient.mk (Finsupp.single n (1 : QK))) =
      (originalDerivative^[n]) (f identityClass) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← FrobeniusVariations.scalar_derivative_monomial _ n,← hf,ih,
      Function.iterate_succ_apply']
    rfl

private theorem solution_ext {f g : ScalarModule →ₗ[QK] Field}
    (hf : connection.IsSolution f) (hg : connection.IsSolution g)
    (h : f identityClass = g identityClass) : f = g := by
  let S := (differentialRightProduct
    (differentialCoefficients FifthFrobenius.rationalOperator)).range
  have he : f.comp S.mkQ = g.comp S.mkQ := by
    apply Finsupp.lhom_ext
    intro n a
    rw [show Finsupp.single n a = a • Finsupp.single n (1 : QK) by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one],LinearMap.map_smul,LinearMap.map_smul]
    congr 1
    change f (Submodule.Quotient.mk (Finsupp.single n (1 : QK))) =
      g (Submodule.Quotient.mk (Finsupp.single n (1 : QK)))
    rw [solution_monomial hf,solution_monomial hg,h]
  apply LinearMap.ext
  intro x
  obtain ⟨P,rfl⟩ := S.mkQ_surjective x
  exact LinearMap.congr_fun he P

theorem realization_functional (p : Parameters) :
    ∃ f : ScalarModule →ₗ[QK] Field, connection.IsSolution f ∧ f identityClass = realization p := by
  apply solution_on_scalarOperatorConnection
  change Finsupp.linearCombination QK (fun n => (originalDerivative^[n]) (realization p))
    (differentialCoefficients FifthFrobenius.rationalOperator) = 0
  simpa [differentialCoefficients,Algebra.smul_def] using
    (rationalOperator_action (realization p)).trans (realization_ordinary_equation p)

def scalarFunctional (p : Parameters) : ScalarModule →ₗ[QK] Field :=
  Classical.choose (realization_functional p)

theorem scalarFunctional_solution (p : Parameters) : connection.IsSolution (scalarFunctional p) :=
  (Classical.choose_spec (realization_functional p)).1

theorem scalarFunctional_value (p : Parameters) : scalarFunctional p identityClass = realization p :=
  (Classical.choose_spec (realization_functional p)).2

private theorem complex_constant_derivative (c : ℂ) :
    originalDerivative (algebraMap ℂ Field c) = 0 := by
  change originalDerivative (embed (PowerSeries.C c)) = 0
  rw [originalDerivative,Derivation.smul_apply,localDerivative_embed,PowerSeries.derivative_C,
    map_zero,smul_zero]

private theorem solution_smul (c : ℂ) {f : ScalarModule →ₗ[QK] Field}
    (hf : connection.IsSolution f) : connection.IsSolution ((algebraMap ℂ Field c) • f) := by
  intro x
  change originalDerivative (algebraMap ℂ Field c*f x) = algebraMap ℂ Field c*f (connection.deriv x)
  rw [Derivation.leibniz,complex_constant_derivative,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  exact congrArg (algebraMap ℂ Field c * ·) (hf x)

/-- The four conifold solutions as horizontal functionals on the actual
scalar module. The ambient function space carries its usual complex scalars. -/
def functionals : Parameters →ₗ[ℂ] (ScalarModule → Field) where
  toFun p := scalarFunctional p
  map_add' p q := by
    have hh : scalarFunctional (p+q) = scalarFunctional p+scalarFunctional q := by
      apply solution_ext (scalarFunctional_solution _)
        (by intro x; simpa only [LinearMap.add_apply,map_add] using
          congrArg₂ (· + ·) (scalarFunctional_solution p x) (scalarFunctional_solution q x))
      simp only [scalarFunctional_value,LinearMap.add_apply,map_add]
    exact congrArg (fun f : ScalarModule →ₗ[QK] Field => (f : ScalarModule → Field)) hh
  map_smul' c p := by
    have hh : scalarFunctional (c • p) = (algebraMap ℂ Field c) • scalarFunctional p := by
      apply solution_ext (scalarFunctional_solution _) (solution_smul c (scalarFunctional_solution p))
      simp only [scalarFunctional_value,LinearMap.smul_apply,map_smul,Algebra.smul_def,
        Algebra.algebraMap_self_apply]
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,Algebra.smul_def]
    simpa only [LinearMap.smul_apply,smul_eq_mul] using LinearMap.congr_fun hh x

theorem functionals_injective : Function.Injective functionals := by
  intro p q h
  apply realization_injective
  have he := congrFun h identityClass
  change scalarFunctional p identityClass = scalarFunctional q identityClass at he
  simpa only [scalarFunctional_value] using he

theorem functionals_finrank : _root_.Module.finrank ℂ (LinearMap.range functionals) = 4 := by
  rw [LinearMap.finrank_range_of_inj functionals_injective]
  exact solutionSpace_finrank

private def variationFunctional (f : ScalarModule →ₗ[QK] Field) : ScalarModule →ₗ[QK] Field :=
  monodromy.toLinearMap.comp f-f

private theorem variationFunctional_solution {f : ScalarModule →ₗ[QK] Field}
    (hf : connection.IsSolution f) : connection.IsSolution (variationFunctional f) := by
  intro x
  change originalDerivative (monodromy (f x)-f x) =
    monodromy (f (connection.deriv x))-f (connection.deriv x)
  rw [map_sub,monodromy_differential]
  change monodromy ((f x)′)-(f x)′ = _
  rw [hf x]

def variationOnFunctions : (ScalarModule → Field) →ₗ[ℂ] (ScalarModule → Field) where
  toFun f x := monodromy (f x)-f x
  map_add' f g := by funext x; simp only [Pi.add_apply,map_add]; ring
  map_smul' c f := by
    funext x
    change (turn.restrictScalars ℂ) (c • f x)-c • f x = c • (turn (f x)-f x)
    rw [map_smul,smul_sub]
    rfl

def moduleVariation : Parameters →ₗ[ℂ] (ScalarModule → Field) :=
  variationOnFunctions.comp functionals

def parameterVariation : Parameters →ₗ[ℂ] Parameters :=
  (FifthLocal.variation (K := ℂ)).codRestrict solutionSpace (by
    intro p
    change RegularSingular.logTranslation p.val-p.val ∈ solutionSpace
    exact (solutionSpace (K := ℂ)).sub_mem (translation_mem p.property) p.property)

theorem realization_parameterVariation (p : Parameters) :
    realization (parameterVariation p) = fieldVariation p := by
  have hraw : (parameterVariation p).val = (p.val.2,0) := by
    apply Prod.ext <;> ext n <;>
      simp [parameterVariation,FifthLocal.variation,RegularSingular.logTranslation]
  change pairMap (FormalLog.ofCoefficients (parameterVariation p).val) = fieldVariation p
  rw [hraw]
  change embed (PowerSeries.mk p.val.2)+embed (PowerSeries.mk 0)*logarithm = fieldVariation p
  have hmk : PowerSeries.mk (0 : ℕ → ℂ) = 0 := by ext n; simp
  simp only [hmk,map_zero,zero_mul,add_zero]
  have hs : PowerSeries.mk p.val.2 = p.val.2 1 • PowerSeries.mk (logCoefficient : ℕ → ℂ) := by
    ext n
    simpa only [PowerSeries.coeff_mk,PowerSeries.coeff_smul,Pi.smul_apply] using
      congrFun (logarithmic_coefficient_classification p.property) n
  rw [hs,embed_smul,fieldVariation_formula]

theorem functionals_parameterVariation (p : Parameters) :
    moduleVariation p = functionals (parameterVariation p) := by
  have hh : variationFunctional (scalarFunctional p) = scalarFunctional (parameterVariation p) := by
    apply solution_ext (variationFunctional_solution (scalarFunctional_solution p))
      (scalarFunctional_solution _)
    change monodromy (scalarFunctional p identityClass)-scalarFunctional p identityClass =
      scalarFunctional (parameterVariation p) identityClass
    rw [scalarFunctional_value,scalarFunctional_value,realization_parameterVariation]
    rfl
  exact congrArg (fun f : ScalarModule →ₗ[QK] Field => (f : ScalarModule → Field)) hh

theorem moduleVariation_mem (p : Parameters) : moduleVariation p ∈ LinearMap.range functionals :=
  ⟨parameterVariation p,(functionals_parameterVariation p).symm⟩

theorem moduleVariation_square_zero (p : Parameters) :
    variationOnFunctions (moduleVariation p) = 0 := by
  rw [functionals_parameterVariation]
  change moduleVariation (parameterVariation p) = 0
  rw [functionals_parameterVariation]
  have hh : parameterVariation (parameterVariation p) = 0 := by
    apply Subtype.ext
    exact FifthLocal.variation_square_zero p
  rw [hh,map_zero]

def logarithmicPoint : Parameters := ⟨logarithmicSolution,logarithmicSolution_satisfies⟩

theorem moduleVariation_formula (p : Parameters) :
    moduleVariation p = p.val.2 1 • moduleVariation logarithmicPoint := by
  have hh : variationFunctional (scalarFunctional p) =
      (algebraMap ℂ Field (p.val.2 1)) • variationFunctional (scalarFunctional logarithmicPoint) := by
    apply solution_ext (variationFunctional_solution (scalarFunctional_solution p))
      (solution_smul _ (variationFunctional_solution (scalarFunctional_solution logarithmicPoint)))
    change monodromy (scalarFunctional p identityClass)-scalarFunctional p identityClass =
      algebraMap ℂ Field (p.val.2 1)*
        (monodromy (scalarFunctional logarithmicPoint identityClass)-scalarFunctional logarithmicPoint identityClass)
    rw [scalarFunctional_value,scalarFunctional_value]
    change fieldVariation p = algebraMap ℂ Field (p.val.2 1)*fieldVariation logarithmicPoint
    rw [fieldVariation_formula,fieldVariation_formula]
    simp [logarithmicPoint,logarithmicSolution,Algebra.smul_def]
  funext x
  simp only [Pi.smul_apply,Algebra.smul_def]
  exact LinearMap.congr_fun hh x

theorem moduleVariation_top_ne_zero : moduleVariation logarithmicPoint ≠ 0 := by
  intro hz
  have he := congrFun hz identityClass
  change monodromy (scalarFunctional logarithmicPoint identityClass)-
    scalarFunctional logarithmicPoint identityClass = 0 at he
  rw [scalarFunctional_value] at he
  exact first_variation_ne_zero he

theorem moduleVariation_range : LinearMap.range moduleVariation =
    Submodule.span ℂ {moduleVariation logarithmicPoint} := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨p.val.2 1,(moduleVariation_formula p).symm⟩
  · intro hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c • logarithmicPoint,map_smul moduleVariation c logarithmicPoint⟩

/-- Exact rank one for the formal turn on four independent horizontal
functionals of the actual fifth-power module over the affine parameter map. -/
theorem moduleVariation_rank : _root_.Module.finrank ℂ (LinearMap.range moduleVariation) = 1 := by
  rw [moduleVariation_range]
  exact finrank_span_singleton moduleVariation_top_ne_zero

end
end BinomialPowerSums.FifthLocal.ConifoldModule
