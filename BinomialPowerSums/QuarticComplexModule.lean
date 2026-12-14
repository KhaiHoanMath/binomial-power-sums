import BinomialPowerSums.QuarticSimple
import BinomialPowerSums.FifthComplexField
import BinomialPowerSums.FrobeniusChainSimplicity

/-!
# Simplicity of the actual ordinary quartic module over ℂ(z)

The three logarithmic variations give a full horizontal basis after
extending constants to `ℂ`. Their last functional evaluates on twice the
actual seed, and the proved complex least order makes that evaluation
injective. The resulting simple connection is identified with the full
derivative span of the actual quartic series.

This does not supply the open local monodromy theorem required to exclude
all degree-one cohomological realizations.
-/

namespace BinomialPowerSums.QuarticComplex

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FrobeniusVariations
open DifferentialEquation CompanionJets PrimeJet FifthComplex
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra FifthComplex.parameter
  rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

local instance quarticLaurentDifferential : Differential L := ⟨laurentD⟩
local instance quarticLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance quarticLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

abbrev RationalModule := QuarticFrobenius.Module

def rationalBasis : Module.Basis (Fin 3) QK RationalModule :=
  (minimalDerivativeBasis QuarticJet.least_rational).map
    (minimalOperatorEquiv QuarticJet.least_rational
      QuarticJet.Frobenius.rationalOperator_annihilates
      QuarticJet.Frobenius.rationalOperator_leading_ne_zero).symm

@[simp] theorem rationalBasis_monomial (i : Fin 3) :
    rationalBasis i = Submodule.Quotient.mk (Finsupp.single i.val (1 : QK)) := by
  apply (minimalOperatorEquiv QuarticJet.least_rational
    QuarticJet.Frobenius.rationalOperator_annihilates
    QuarticJet.Frobenius.rationalOperator_leading_ne_zero).injective
  rw [rationalBasis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,
    minimalOperatorEquiv_mk]
  apply Subtype.ext
  rw [minimalDerivativeBasis_apply]
  change laurentJet _ i.val = Finsupp.linearCombination QK
    (fun n => HahnSeries.ofPowerSeries ℤ ℚ
      ((PowerSeries.derivative ℚ)^[n] (PowerSeries.mk QuarticJet.primary)))
      (Finsupp.single i.val 1)
  simp only [Finsupp.linearCombination_single,one_smul]
  rfl

abbrev Module := Fin 3 → K

def connection : Connection K Module :=
  Connection.extend QuarticFrobenius.connection rationalBasis

def complexSeed : PowerSeries ℂ :=
  PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk QuarticJet.primary)

def complexJet (n : ℕ) : L := emb ((PowerSeries.derivative ℂ)^[n] complexSeed)

theorem initial_jets_independent :
    LinearIndependent K (fun i : Fin 3 => complexJet i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  by_contra hi
  have h : HasComplexOrderAtMost 2 (PowerSeries.mk QuarticJet.primary) := by
    refine ⟨a,⟨i,hi⟩,?_⟩
    change (∑ j, (a j : L)*complexJet j.val) = 0
    simpa only [Algebra.smul_def] using ha
  have hle := QuarticJet.least_complex.2 h
  omega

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
  funext i
  exact sub_eq_zero.mp (ha i)

def rationalFunctionals : Fin 3 → RationalModule →ₗ[QK] E :=
  Classical.choose quartic_independent_solutions

theorem rationalFunctionals_solution (i : Fin 3) :
    QuarticFrobenius.connection.IsSolution (rationalFunctionals i) :=
  (Classical.choose_spec quartic_independent_solutions).1 i

theorem rationalFunctionals_value (i : Fin 3) :
    rationalFunctionals i (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) =
      (variation QuarticJet.Frobenius.monodromy)^[i.val]
        QuarticJet.Frobenius.logarithmicSolution :=
  (Classical.choose_spec quartic_independent_solutions).2.2 i

theorem rationalFunctionals_independent : LinearIndependent E rationalFunctionals :=
  Connection.independent_over_solution_field QuarticFrobenius.connection
    (fun a ha => FormalLog.Constants.logarithm_constants a ha)
    rationalFunctionals rationalFunctionals_solution
    (Classical.choose_spec quartic_independent_solutions).2.1

private theorem rational_variation_next (i : Fin 2) :
    variationFunctional (rationalFunctionals i.castSucc) = rationalFunctionals i.succ := by
  apply solution_ext
    (variationFunctional_isSolution (rationalFunctionals_solution i.castSucc))
    (rationalFunctionals_solution i.succ)
  rw [variationFunctional_apply,rationalFunctionals_value,rationalFunctionals_value]
  simp only [Fin.val_castSucc,Fin.val_succ,Function.iterate_succ_apply']

private theorem rational_variation_last : variationFunctional (rationalFunctionals 2) = 0 := by
  apply solution_ext (variationFunctional_isSolution (rationalFunctionals_solution 2))
    (by intro x; simp)
  rw [variationFunctional_apply,rationalFunctionals_value]
  exact QuarticJet.Frobenius.third_variation

def basisFunctionals (i : Fin 3) : Module →ₗ[K] E :=
  Connection.extendFunctional rationalBasis (rationalFunctionals i)

theorem basisFunctionals_solution (i : Fin 3) : connection.IsSolution (basisFunctionals i) :=
  Connection.extend_solution QuarticFrobenius.connection rationalBasis
    (rationalFunctionals_solution i)

theorem basisFunctionals_independent : LinearIndependent E basisFunctionals :=
  Connection.independent_extended rationalBasis rationalFunctionals rationalFunctionals_independent

theorem basisFunctionals_span : Submodule.span E (Set.range basisFunctionals) = ⊤ := by
  apply basisFunctionals_independent.span_eq_top_of_card_eq_finrank
  rw [_root_.Module.finrank_linearMap_self,_root_.Module.finrank_pi]

/-- A full local solution system after extending constants to `ℂ`. -/
theorem full_solutions : connection.FullSolutions E :=
  Connection.full_extended QuarticFrobenius.connection rationalBasis
    rationalFunctionals rationalFunctionals_solution rationalFunctionals_independent

private theorem turn_complex (c : ℂ) :
    turn (algebraMap ℂ E c) = algebraMap ℂ E c :=
  ((FormalLog.turn L).restrictScalars ℂ).commutes c

def variationMap : (Module →ₗ[K] E) →ₗ[ℂ] (Module →ₗ[K] E) :=
  Connection.constantVariation turn turn_complex

private theorem variation_extended (f : RationalModule →ₗ[QK] E) :
    variationMap (Connection.extendFunctional rationalBasis f) =
      Connection.extendFunctional rationalBasis (variationFunctional f) := by
  apply Connection.restriction_injective rationalBasis
  apply LinearMap.ext
  intro v
  change turn (Connection.extendFunctional rationalBasis f
      (Connection.inclusion rationalBasis v)) -
      Connection.extendFunctional rationalBasis f (Connection.inclusion rationalBasis v) =
    Connection.extendFunctional rationalBasis (variationFunctional f)
      (Connection.inclusion rationalBasis v)
  simp only [Connection.extendFunctional_inclusion]
  rfl

theorem variation_next (i : Fin 2) :
    variationMap (basisFunctionals i.castSucc) = basisFunctionals i.succ := by
  rw [basisFunctionals,variation_extended,rational_variation_next]
  rfl

theorem variation_last : variationMap (basisFunctionals 2) = 0 := by
  rw [basisFunctionals,variation_extended,rational_variation_last]
  ext x
  simp [Connection.extendFunctional]

theorem basisFunctionals_chain (i : Fin 3) :
    (variationMap^i.val) (basisFunctionals 0) = basisFunctionals i := by
  fin_cases i
  · rfl
  · change (variationMap^1) (basisFunctionals 0) = basisFunctionals 1
    simpa using variation_next (0 : Fin 2)
  · change (variationMap^2) (basisFunctionals 0) = basisFunctionals 2
    rw [pow_succ' variationMap 1,Module.End.mul_apply,pow_one]
    have h0 : variationMap (basisFunctionals 0) = basisFunctionals 1 := by
      simpa using variation_next (0 : Fin 2)
    have h1 : variationMap (basisFunctionals 1) = basisFunctionals 2 := by
      simpa using variation_next (1 : Fin 2)
    rw [h0,h1]

theorem variation_cube_zero : (variationMap^3) (basisFunctionals 0) = 0 := by
  rw [pow_succ' variationMap 2,Module.End.mul_apply,
    show (variationMap^2) (basisFunctionals 0) = basisFunctionals 2 from
      basisFunctionals_chain 2,variation_last]

private theorem log_derivative_twice (f : E) (n : ℕ) :
    (QuarticJet.Frobenius.logDerivative^[n]) (2*f) =
      2*(QuarticJet.Frobenius.logDerivative^[n]) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,show
      2*(QuarticJet.Frobenius.logDerivative^[n]) f =
        (QuarticJet.Frobenius.logDerivative^[n]) f +
        (QuarticJet.Frobenius.logDerivative^[n]) f by ring,map_add]
    rw [Function.iterate_succ_apply']
    ring

private theorem expand_seed :
    FifthFrobenius.embedQ (PowerSeries.mk QuarticJet.primary) =
      QuarticJet.Frobenius.embed QuarticJet.f₀ := by
  change QuarticJet.Frobenius.embed
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk QuarticJet.primary)) = _
  congr 1

private theorem embedQ_jet (n : ℕ) :
    FifthFrobenius.embedQ
        ((PowerSeries.derivative ℚ)^[n] (PowerSeries.mk QuarticJet.primary)) =
      QuarticJet.Frobenius.coefficient (complexJet n) := by
  change QuarticJet.Frobenius.coefficient
      (emb (PowerSeries.map (Rat.castHom ℂ)
        ((PowerSeries.derivative ℚ)^[n] (PowerSeries.mk QuarticJet.primary)))) =
    QuarticJet.Frobenius.coefficient
      (emb ((PowerSeries.derivative ℂ)^[n]
        (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk QuarticJet.primary))))
  congr 2
  ext k
  simp only [PowerSeries.coeff_map,PowerSeries.coeff_iterate_derivative,map_mul,map_natCast]

private theorem rational_top_basis (i : Fin 3) :
    rationalFunctionals 2 (rationalBasis i) =
      2*QuarticJet.Frobenius.coefficient (complexJet i.val) := by
  rw [rationalBasis_monomial,solution_monomial (rationalFunctionals_solution 2),
    rationalFunctionals_value]
  change (QuarticJet.Frobenius.logDerivative^[i.val])
    ((variation QuarticJet.Frobenius.monodromy)^[2]
      QuarticJet.Frobenius.logarithmicSolution) = _
  rw [QuarticJet.Frobenius.second_variation,← expand_seed,log_derivative_twice,
    FifthFrobenius.SeedFunctional.embedQ_iterate,embedQ_jet]

/-- The last complex functional evaluates on twice the actual seed. -/
theorem topFunctional_value (a : Module) :
    basisFunctionals 2 a = 2*QuarticJet.Frobenius.coefficient (seedMap a) := by
  change (∑ i, algebraMap K E (a i)*rationalFunctionals 2 (rationalBasis i)) = _
  simp only [rational_top_basis]
  change (∑ i, algebraMap K E (a i)*(2*QuarticJet.Frobenius.coefficient (complexJet i.val))) =
    2*QuarticJet.Frobenius.coefficient (∑ i, a i • complexJet i.val)
  simp only [map_sum,Algebra.smul_def,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (QuarticJet.Frobenius.coefficient (algebraMap K L (a i)))*
      (2*QuarticJet.Frobenius.coefficient (complexJet i.val)) = _
  ring

theorem topFunctional_injective : Function.Injective (basisFunctionals 2) := by
  intro a b h
  rw [topFunctional_value,topFunctional_value] at h
  apply seedMap_injective
  apply QuarticJet.Frobenius.coefficient.injective
  exact mul_left_cancel₀ (by norm_num : (2 : E) ≠ 0) h

/-- The actual quartic module is simple over the complex parameter field. -/
theorem simple : connection.Simple := by
  apply Connection.simple_of_full_variation_chain connection
    (fun a ha => FormalLog.Constants.logarithm_constants a ha)
    turn turn_complex 2 (basisFunctionals 0)
  · intro i
    change connection.IsSolution ((variationMap^i.val) (basisFunctionals 0))
    rw [basisFunctionals_chain]
    exact basisFunctionals_solution i
  · change LinearIndependent E (fun i : Fin 3 => (variationMap^i.val) (basisFunctionals 0))
    simpa only [basisFunctionals_chain] using basisFunctionals_independent
  · change Submodule.span E (Set.range
      (fun i : Fin 3 => (variationMap^i.val) (basisFunctionals 0))) = ⊤
    simpa only [basisFunctionals_chain] using basisFunctionals_span
  · exact variation_cube_zero
  · change Function.Injective ((variationMap^2) (basisFunctionals 0))
    rw [show (variationMap^2) (basisFunctionals 0) = basisFunctionals 2 from
      basisFunctionals_chain 2]
    exact topFunctional_injective

theorem rank_three : _root_.Module.finrank K Module = 3 := by
  simp only [Module,_root_.Module.finrank_pi,Fintype.card_fin]

/-- Evaluation on the actual seed commutes with ordinary differentiation. -/
theorem seedMap_horizontal (a : Module) :
    laurentD (seedMap a) = seedMap (connection.deriv a) := by
  have h := basisFunctionals_solution 2 a
  change QuarticJet.Frobenius.logDerivative (basisFunctionals 2 a) =
    basisFunctionals 2 (connection.deriv a) at h
  rw [topFunctional_value,topFunctional_value,Derivation.leibniz] at h
  have h2 : QuarticJet.Frobenius.logDerivative (2 : E) = 0 :=
    Derivation.map_natCast _ 2
  rw [h2,smul_zero,add_zero] at h
  have hd : QuarticJet.Frobenius.logDerivative
      (QuarticJet.Frobenius.coefficient (seedMap a)) =
      QuarticJet.Frobenius.coefficient (laurentD (seedMap a)) :=
    FormalLog.derivative_coefficient L QuarticJet.x⁻¹ (seedMap a)
  rw [hd,smul_eq_mul] at h
  apply QuarticJet.Frobenius.coefficient.injective
  exact mul_left_cancel₀ (by norm_num : (2 : E) ≠ 0) h

@[simp] theorem seedMap_single (i : Fin 3) :
    seedMap (Pi.single i 1) = complexJet i.val := by
  simp [seedMap,Pi.single_apply,Algebra.smul_def]

theorem complexJet_succ (n : ℕ) : laurentD (complexJet n) = complexJet (n+1) := by
  rw [complexJet,deriv_emb,complexJet,Function.iterate_succ_apply']

/-- The span of every derivative of the actual ordinary quartic seed. -/
def derivativeSpan : Submodule K L := Submodule.span K (Set.range complexJet)

theorem seedMap_range : seedMap.range = derivativeSpan := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    change (∑ i, a i • complexJet i.val) ∈ derivativeSpan
    apply Submodule.sum_mem
    intro i _
    exact derivativeSpan.smul_mem _ (Submodule.subset_span ⟨i.val,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact ⟨Pi.single 0 1,seedMap_single 0⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨connection.deriv a,?_⟩
      rw [← seedMap_horizontal,ha,complexJet_succ]

/-- The coordinate module is exactly the actual derivative span. -/
def seedEquiv : Module ≃ₗ[K] derivativeSpan :=
  (LinearEquiv.ofInjective seedMap seedMap_injective).trans
    (LinearEquiv.ofEq _ _ seedMap_range)

@[simp] theorem seedEquiv_coe (a : Module) : (seedEquiv a : L) = seedMap a := rfl

theorem derivativeSpan_rank : _root_.Module.finrank K derivativeSpan = 3 := by
  rw [← LinearEquiv.finrank_eq seedEquiv]
  exact rank_three

theorem derivativeSpan_stable {f : L} (hf : f ∈ derivativeSpan) :
    laurentD f ∈ derivativeSpan := by
  rw [← seedMap_range] at hf ⊢
  obtain ⟨a,rfl⟩ := hf
  exact ⟨connection.deriv a,(seedMap_horizontal a).symm⟩

/-- No proper nonzero complex rational subspace of the actual derivative
span is stable under differentiation. -/
theorem derivativeSpan_simple (S : Submodule K L) (hS : S ≤ derivativeSpan)
    (hD : ∀ f ∈ S, laurentD f ∈ S) : S = ⊥ ∨ S = derivativeSpan := by
  have hstable : connection.Stable (S.comap seedMap) := by
    intro a ha
    change seedMap (connection.deriv a) ∈ S
    rw [← seedMap_horizontal]
    exact hD (seedMap a) ha
  rcases simple.2 (S.comap seedMap) hstable with hz | ht
  · left
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    have hr : f ∈ seedMap.range := by rw [seedMap_range]; exact hS hf
    obtain ⟨a,rfl⟩ := hr
    have ha : a ∈ S.comap seedMap := hf
    rw [hz,Submodule.mem_bot] at ha
    rw [ha,map_zero]
  · right
    apply le_antisymm hS
    intro f hf
    rw [← seedMap_range] at hf
    obtain ⟨a,rfl⟩ := hf
    have ha : a ∈ S.comap seedMap := by rw [ht]; trivial
    exact ha

/-- Every nonzero rational differential transform of the quartic seed
generates the same full derivative span. -/
theorem nonzero_generates_derivativeSpan {f : L} (hf : f ∈ derivativeSpan) (hne : f ≠ 0) :
    Submodule.span K (Set.range (fun n : ℕ => (laurentD^[n]) f)) = derivativeSpan := by
  let S := Submodule.span K (Set.range (fun n : ℕ => (laurentD^[n]) f))
  have hiter (n : ℕ) : (laurentD^[n]) f ∈ derivativeSpan := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact derivativeSpan_stable ih
  have hle : S ≤ derivativeSpan := Submodule.span_le.mpr (by
    rintro _ ⟨n,rfl⟩
    exact hiter n)
  have hstable : ∀ g ∈ S, laurentD g ∈ S := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n,rfl⟩ := hy
      rw [← Function.iterate_succ_apply' laurentD n f]
      exact Submodule.subset_span ⟨n+1,rfl⟩
    | zero => simp only [map_zero]; exact S.zero_mem
    | add y z hy hz ihy ihz =>
      rw [map_add]
      exact S.add_mem ihy ihz
    | smul a y hy ih =>
      have he : laurentD (a • y) = FifthComplex.parameter.deriv a • y + a • laurentD y := by
        change laurentD (algebraMap K L a*y) = _
        rw [Derivation.leibniz,parameter_laurent]
        simp only [Algebra.smul_def,smul_eq_mul]
        ring
      rw [he]
      exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ ih)
  rcases derivativeSpan_simple S hle hstable with hz | ht
  · have hm : f ∈ S := Submodule.subset_span ⟨0,rfl⟩
    rw [hz,Submodule.mem_bot] at hm
    exact (hne hm).elim
  · exact ht

end
end BinomialPowerSums.QuarticComplex
