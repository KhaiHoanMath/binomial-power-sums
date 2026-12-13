import BinomialPowerSums.FrobeniusVariationIndependence

/-! # Faithful seed evaluation in the fifth-power logarithm field

The minimal-operator quotient already embeds into the rational Laurent
field by evaluation on the actual seed. Extending coefficients and then
adjoining the formal logarithm preserves this injection. A horizontal
functional with value six times the seed at the identity class is
therefore injective.
-/
namespace BinomialPowerSums.FifthFrobenius.SeedFunctional
open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FrobeniusVariations
open DifferentialEquation PrimeJet CompanionJets
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "E" => QuarticJet.Frobenius.LogField
local notation "Dlog" => QuarticJet.Frobenius.logDerivative
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential E := ⟨Dlog⟩
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra

abbrev SeedModule := ScalarModule (differentialCoefficients rationalOperator)

def extendCoefficients : LaurentSeries ℚ →+* L where
  toFun x := x.map (Rat.castHom ℂ)
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one (Rat.castHom ℂ).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (Rat.castHom ℂ).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (Rat.castHom ℂ).toNonUnitalRingHom

theorem extend_series (f : PowerSeries ℚ) :
    extendCoefficients (f : LaurentSeries ℚ) =
      emb (PowerSeries.map (Rat.castHom ℂ) f) := by
  ext i
  change Rat.castHom ℂ ((f : LaurentSeries ℚ).coeff i) =
    ((PowerSeries.map (Rat.castHom ℂ) f : PowerSeries ℂ) : L).coeff i
  rw [PowerSeries.coeff_coe,PowerSeries.coeff_coe,PowerSeries.coeff_map]
  split <;> simp

theorem extend_parameter (a : K) :
    extendCoefficients (algebraMap K (LaurentSeries ℚ) a) =
      QuarticJet.Frobenius.baseMap a := by
  have hp (p : Polynomial ℚ) :
      extendCoefficients (algebraMap K (LaurentSeries ℚ) (algebraMap (Polynomial ℚ) K p)) =
      QuarticJet.Frobenius.baseMap (algebraMap (Polynomial ℚ) K p) := by
    rw [QuarticJet.Frobenius.baseMap_polynomial]
    change extendCoefficients ((p : K) : LaurentSeries ℚ) = _
    rw [← RatFunc.coe_coe,extend_series,Polynomial.polynomial_map_coe]
  induction a using RatFunc.induction_on with
  | f p q _ => simp only [map_div₀,hp]

def logExpansion : LaurentSeries ℚ →ₐ[K] E :=
  { QuarticJet.Frobenius.coefficient.comp extendCoefficients with
    commutes' := fun a => congrArg QuarticJet.Frobenius.coefficient (extend_parameter a) }

theorem logExpansion_series (f : PowerSeries ℚ) :
    logExpansion (f : LaurentSeries ℚ) = embedQ f := by
  change QuarticJet.Frobenius.coefficient (extendCoefficients (f : LaurentSeries ℚ)) = _
  rw [extend_series]
  rfl

def seedFunctional : SeedModule →ₗ[K] E :=
  logExpansion.toLinearMap.comp ((formalJetMap FifthLocal.fifthSeries).range.subtype.comp
    (minimalOperatorEquiv fifth_minimal_with_long_block.1 rationalOperator_annihilates
      rationalOperator_leading_ne_zero).toLinearMap)

theorem seedFunctional_injective : Function.Injective seedFunctional :=
  logExpansion.injective.comp (Subtype.val_injective.comp
    (minimalOperatorEquiv fifth_minimal_with_long_block.1 rationalOperator_annihilates
      rationalOperator_leading_ne_zero).injective)

theorem seedFunctional_monomial (n : ℕ) :
    seedFunctional (Submodule.Quotient.mk (Finsupp.single n (1 : K))) =
      embedQ ((PowerSeries.derivative ℚ)^[n] FifthLocal.fifthSeries) := by
  simp only [seedFunctional,LinearMap.comp_apply]
  change logExpansion (formalJetMap FifthLocal.fifthSeries (Finsupp.single n 1)) = _
  rw [formalJetMap,Finsupp.linearCombination_single,one_smul]
  exact logExpansion_series _

theorem embedQ_derivative (f : PowerSeries ℚ) :
    Dlog (embedQ f) = embedQ (PowerSeries.derivative ℚ f) := by
  change FormalLog.derivative L QuarticJet.x⁻¹
      (QuarticJet.Frobenius.coefficient (emb (PowerSeries.map (Rat.castHom ℂ) f))) = _
  rw [FormalLog.derivative_coefficient]
  change QuarticJet.Frobenius.coefficient (laurentD (emb (PowerSeries.map (Rat.castHom ℂ) f))) = _
  rw [deriv_emb]
  change QuarticJet.Frobenius.coefficient (emb
      (PowerSeries.derivative ℂ (PowerSeries.map (Rat.castHom ℂ) f))) =
    QuarticJet.Frobenius.coefficient (emb
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.derivative ℚ f)))
  apply congrArg QuarticJet.Frobenius.coefficient
  apply congrArg emb
  ext n
  simp [PowerSeries.coeff_derivative,PowerSeries.coeff_map]

theorem embedQ_iterate (f : PowerSeries ℚ) (n : ℕ) :
    (Dlog^[n]) (embedQ f) = embedQ ((PowerSeries.derivative ℚ)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,embedQ_derivative,Function.iterate_succ_apply']

private theorem derivative_six (f : E) (n : ℕ) :
    (Dlog^[n]) (6*f) = 6*(Dlog^[n]) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Derivation.leibniz]
    have h6 : Dlog (6 : E) = 0 := by
      rw [show (6 : E) = (6 : ℕ) • (1 : E) by simp]
      rw [map_nsmul,Derivation.map_one_eq_zero,nsmul_zero]
    simp only [h6,smul_eq_mul,mul_zero,add_zero,Function.iterate_succ_apply']

theorem eq_six_seed {f : SeedModule →ₗ[K] E}
    (hf : (scalarOperatorConnection (differentialCoefficients rationalOperator)).IsSolution f)
    (hv : f (Submodule.Quotient.mk (Finsupp.single 0 (1 : K))) =
      6*embedQ FifthLocal.fifthSeries) : f = (6 : E) • seedFunctional := by
  have hn (n : ℕ) : f (Submodule.Quotient.mk (Finsupp.single n (1 : K))) =
      6*seedFunctional (Submodule.Quotient.mk (Finsupp.single n (1 : K))) := by
    rw [solution_monomial hf,hv,derivative_six,embedQ_iterate,seedFunctional_monomial]
  apply LinearMap.ext
  intro x
  obtain ⟨P,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction P using Finsupp.induction with
  | zero => simp
  | @single_add n a P _ _ ih =>
    rw [show (Finsupp.single n a + P) = a • Finsupp.single n 1 + P by simp]
    simp only [Submodule.Quotient.mk_add,Submodule.Quotient.mk_smul,map_add,
      LinearMap.smul_apply,ih]
    rw [f.map_smul,seedFunctional.map_smul,hn]
    simp only [Algebra.smul_def, map_ofNat]
    ring

theorem injective_of_seed_value {f : SeedModule →ₗ[K] E}
    (hf : (scalarOperatorConnection (differentialCoefficients rationalOperator)).IsSolution f)
    (hv : f (Submodule.Quotient.mk (Finsupp.single 0 (1 : K))) =
      6*embedQ FifthLocal.fifthSeries) : Function.Injective f := by
  rw [eq_six_seed hf hv]
  intro x y h
  apply seedFunctional_injective
  exact mul_left_cancel₀ (by norm_num : (6 : E) ≠ 0) h

end
end BinomialPowerSums.FifthFrobenius.SeedFunctional
