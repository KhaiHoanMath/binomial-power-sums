import BinomialPowerSums.FifthComplexField

/-!
# The actual fifth-power differential module over ℂ(z)

The scalar extension of the rational minimal module has a full horizontal
system in the same logarithm field. Its top functional remains injective:
this uses the proved least order over ℂ(z), rather than an assumption
that simplicity survives arbitrary extension of constants.
-/

namespace BinomialPowerSums.FifthComplex

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FrobeniusVariations
open DifferentialEquation CompanionJets PrimeJet
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

abbrev RationalModule := FifthFrobenius.Full.Module

def rationalBasis : Module.Basis (Fin 4) QK RationalModule :=
  (minimalDerivativeBasis FifthSeedOrder.least_rational).map
    (minimalOperatorEquiv FifthSeedOrder.least_rational
      FifthFrobenius.rationalOperator_annihilates
      FifthFrobenius.rationalOperator_leading_ne_zero).symm

@[simp] theorem rationalBasis_monomial (i : Fin 4) :
    rationalBasis i = Submodule.Quotient.mk (Finsupp.single i.val (1 : QK)) := by
  apply (minimalOperatorEquiv FifthSeedOrder.least_rational
    FifthFrobenius.rationalOperator_annihilates
    FifthFrobenius.rationalOperator_leading_ne_zero).injective
  rw [rationalBasis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,
    minimalOperatorEquiv_mk]
  apply Subtype.ext
  rw [minimalDerivativeBasis_apply]
  change laurentJet _ i.val = Finsupp.linearCombination QK
    (fun n => HahnSeries.ofPowerSeries ℤ ℚ
      ((PowerSeries.derivative ℚ)^[n] (PowerSeries.mk fun n => (ordinary 5 n : ℚ))))
      (Finsupp.single i.val 1)
  simp only [Finsupp.linearCombination_single,one_smul]
  rfl

abbrev Module := Fin 4 → K

/-- The coefficient extension of the actual rational minimal module. -/
def connection : Connection K Module :=
  Connection.extend FifthFrobenius.Full.connection rationalBasis

def complexSeed : PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ) FifthLocal.fifthSeries

def complexJet (n : ℕ) : L := emb ((PowerSeries.derivative ℂ)^[n] complexSeed)

/-- The four initial derivatives remain linearly independent over ℂ(z). -/
theorem initial_jets_independent : LinearIndependent K (fun i : Fin 4 => complexJet i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  by_contra hi
  have h : HasComplexOrderAtMost 3 FifthLocal.fifthSeries := by
    refine ⟨a,⟨i,hi⟩,?_⟩
    change (∑ j, (a j : L)*complexJet j.val) = 0
    simpa only [Algebra.smul_def] using ha
  have hle := FifthSeedOrder.least_complex.2 h
  omega

/-- Evaluation of a complex coefficient vector on the actual seed jets. -/
def seedMap : Module →ₗ[K] L where
  toFun a := ∑ i, a i • complexJet i.val
  map_add' a b := by
    simp only [Pi.add_apply,Algebra.smul_def,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul,Finset.smul_sum]

theorem seedMap_injective : Function.Injective seedMap := by
  intro a b h
  have hz : seedMap (a-b) = 0 := by rw [map_sub,h,sub_self]
  have ha : ∀ i, (a-b) i = 0 :=
    Fintype.linearIndependent_iff.mp initial_jets_independent (a-b) hz
  apply funext
  intro i
  exact sub_eq_zero.mp (ha i)

private theorem embedQ_jet (n : ℕ) :
    FifthFrobenius.embedQ ((PowerSeries.derivative ℚ)^[n] FifthLocal.fifthSeries) =
      QuarticJet.Frobenius.coefficient (complexJet n) := by
  change QuarticJet.Frobenius.coefficient
      (emb (PowerSeries.map (Rat.castHom ℂ)
        ((PowerSeries.derivative ℚ)^[n] FifthLocal.fifthSeries))) =
    QuarticJet.Frobenius.coefficient
      (emb ((PowerSeries.derivative ℂ)^[n]
        (PowerSeries.map (Rat.castHom ℂ) FifthLocal.fifthSeries)))
  congr 2
  ext k
  simp only [PowerSeries.coeff_map,PowerSeries.coeff_iterate_derivative,map_mul,map_natCast]

private theorem top_eq_six_seed : FifthFrobenius.Full.basisFunctionals 3 =
    (6 : E) • FifthFrobenius.SeedFunctional.seedFunctional := by
  apply FifthFrobenius.SeedFunctional.eq_six_seed
    (FifthFrobenius.Full.basisFunctionals_solution 3)
  rw [FifthFrobenius.Full.basisFunctionals_value]
  exact FifthFrobenius.third_variation

def topFunctional : Module →ₗ[K] E :=
  Connection.extendFunctional rationalBasis (FifthFrobenius.Full.basisFunctionals 3)

/-- The extended top functional evaluates on six times the actual seed. -/
theorem topFunctional_value (a : Module) : topFunctional a =
    6*QuarticJet.Frobenius.coefficient (seedMap a) := by
  change (∑ i, algebraMap K E (a i)*FifthFrobenius.Full.basisFunctionals 3 (rationalBasis i)) = _
  simp only [top_eq_six_seed,LinearMap.smul_apply,smul_eq_mul,rationalBasis_monomial,
    FifthFrobenius.SeedFunctional.seedFunctional_monomial,embedQ_jet]
  change (∑ i, algebraMap K E (a i)*(6*QuarticJet.Frobenius.coefficient (complexJet i.val))) =
    6*QuarticJet.Frobenius.coefficient (∑ i, a i • complexJet i.val)
  simp only [map_sum,Algebra.smul_def,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (QuarticJet.Frobenius.coefficient (algebraMap K L (a i)))*
      (6*QuarticJet.Frobenius.coefficient (complexJet i.val)) = _
  ring

theorem topFunctional_injective : Function.Injective topFunctional := by
  intro a b h
  rw [topFunctional_value,topFunctional_value] at h
  apply seedMap_injective
  apply QuarticJet.Frobenius.coefficient.injective
  exact mul_left_cancel₀ (by norm_num : (6 : E) ≠ 0) h

/-- The actual fifth-power module is simple after extending constants
to ℂ. The common-top argument is applied over the enlarged base field. -/
theorem simple : connection.Simple := by
  apply Connection.simple_extended FifthFrobenius.Full.connection rationalBasis
    FifthFrobenius.Full.basisFunctionals FifthFrobenius.Full.basisFunctionals_solution
    FifthFrobenius.Full.basisFunctionals_independent turn
    (FifthFrobenius.Full.basisFunctionals 3) topFunctional_injective
  intro f hf hne
  obtain ⟨n,c,_,hc,he⟩ := FifthFrobenius.Full.common_top f hf hne
  exact ⟨n,c,hc,he⟩

theorem full_solutions : connection.FullSolutions E :=
  Connection.full_extended FifthFrobenius.Full.connection rationalBasis
    FifthFrobenius.Full.basisFunctionals FifthFrobenius.Full.basisFunctionals_solution
    FifthFrobenius.Full.basisFunctionals_independent

theorem rank_four : _root_.Module.finrank K Module = 4 := by
  simp only [Module,Module.finrank_pi,Fintype.card_fin]

end
end BinomialPowerSums.FifthComplex
