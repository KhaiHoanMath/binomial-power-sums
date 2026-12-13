import BinomialPowerSums.FifthSimple
import BinomialPowerSums.HigherHorizontalIndependence

/-! # Simplicity of the actual ordinary quartic minimal module

The three constructed logarithmic variations form a complete local solution
system. Their common top variation evaluates injectively on the actual
minimal seed module, which proves simplicity over `ℚ(z)`. Both completeness
and faithful seed evaluation are established here, without a Galois-group
or irreducibility hypothesis.
-/

namespace BinomialPowerSums.QuarticFrobenius

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FrobeniusVariations
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "E" => QuarticJet.Frobenius.LogField
local notation "σ" => QuarticJet.Frobenius.monodromy
local notation "Dlog" => QuarticJet.Frobenius.logDerivative

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential E := ⟨Dlog⟩

/-- The actual rank-three minimal scalar module of the ordinary quartic seed. -/
abbrev Module := ScalarModule
  (differentialCoefficients QuarticJet.Frobenius.rationalOperator)

abbrev connection := scalarOperatorConnection
  (differentialCoefficients QuarticJet.Frobenius.rationalOperator)

theorem module_finrank : _root_.Module.finrank K Module = 3 :=
  QuarticJet.Frobenius.quartic_minimal_with_long_block.2.2.2.1

local instance : FiniteDimensional K Module :=
  FiniteDimensional.of_finrank_pos (by rw [module_finrank]; decide)

local instance : Nontrivial Module :=
  _root_.Module.nontrivial_of_finrank_pos (R := K) (by rw [module_finrank]; decide)

private theorem fundamental_functionals :
    ∃ u : Fin 3 → Module →ₗ[K] E,
      (∀ i, connection.IsSolution (u i)) ∧
      LinearIndependent E u ∧ Submodule.span E (Set.range u) = ⊤ ∧
      ∀ i, u i (Submodule.Quotient.mk (Finsupp.single 0 (1 : K))) =
        (variation σ)^[i.val] QuarticJet.Frobenius.logarithmicSolution := by
  obtain ⟨u,hu,hc,he⟩ := quartic_independent_solutions
  have hi : LinearIndependent E u :=
    Connection.independent_over_solution_field («K» := K) (C := ℂ) («L» := E) connection
      (fun a ha => FormalLog.Constants.logarithm_constants a ha) u hu hc
  refine ⟨u,hu,hi,hi.span_eq_top_of_card_eq_finrank ?_,he⟩
  rw [_root_.Module.finrank_linearMap_self,module_finrank]
  rfl

private def basisFunctionals : Fin 3 → Module →ₗ[K] E :=
  Classical.choose fundamental_functionals

private theorem basisFunctionals_solution (i : Fin 3) :
    connection.IsSolution (basisFunctionals i) :=
  (Classical.choose_spec fundamental_functionals).1 i

private theorem basisFunctionals_independent : LinearIndependent E basisFunctionals :=
  (Classical.choose_spec fundamental_functionals).2.1

private theorem basisFunctionals_span : Submodule.span E (Set.range basisFunctionals) = ⊤ :=
  (Classical.choose_spec fundamental_functionals).2.2.1

private theorem basisFunctionals_value (i : Fin 3) :
    basisFunctionals i (Submodule.Quotient.mk (Finsupp.single 0 (1 : K))) =
      (variation σ)^[i.val] QuarticJet.Frobenius.logarithmicSolution :=
  (Classical.choose_spec fundamental_functionals).2.2.2 i

/-- The actual logarithm field contains a full system of quartic solutions. -/
theorem full_solutions : connection.FullSolutions E := by
  have hle : Submodule.span E (Set.range basisFunctionals) ≤
      Submodule.span E {f | connection.IsSolution f} :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact basisFunctionals_solution i)
  rw [basisFunctionals_span] at hle
  intro f
  exact hle Submodule.mem_top

private theorem constant_expansion (f : Module →ₗ[K] E)
    (hf : connection.IsSolution f) :
    ∃ a : Fin 3 → ℂ, ∀ x, f x =
      ∑ i, algebraMap ℂ E (a i) * basisFunctionals i x := by
  have hm : f ∈ Submodule.span E (Set.range basisFunctionals) := by
    rw [basisFunctionals_span]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hm
  have hconst := Connection.constants_of_solution_sum Finset.univ a basisFunctionals
    basisFunctionals_solution basisFunctionals_independent (by rw [ha]; exact hf)
  have hc (i : Fin 3) : ∃ c : ℂ, a i = algebraMap ℂ E c :=
    FormalLog.Constants.logarithm_constants (a i) (hconst i (Finset.mem_univ i))
  choose c hc using hc
  refine ⟨c,fun x => ?_⟩
  have hx := congrArg (fun g : Module →ₗ[K] E => g x) ha
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hc] using hx.symm

private theorem variation_next (i : Fin 2) :
    variationFunctional (basisFunctionals i.castSucc) = basisFunctionals i.succ := by
  apply solution_ext (variationFunctional_isSolution (basisFunctionals_solution i.castSucc))
    (basisFunctionals_solution i.succ)
  rw [variationFunctional_apply,basisFunctionals_value,basisFunctionals_value]
  simp only [Fin.val_castSucc,Fin.val_succ,Function.iterate_succ_apply']

private theorem variation_last : variationFunctional (basisFunctionals 2) = 0 := by
  apply solution_ext (variationFunctional_isSolution (basisFunctionals_solution 2))
    (by intro x; simp)
  rw [variationFunctional_apply,basisFunctionals_value]
  exact QuarticJet.Frobenius.third_variation

private theorem variation_add (u v : E) :
    variation σ (u+v) = variation σ u + variation σ v := by
  simp only [variation,map_add]
  ring

private theorem variation_complex_mul (c : ℂ) (u : E) :
    variation σ (algebraMap ℂ E c*u) = algebraMap ℂ E c*variation σ u := by
  have hc : σ (algebraMap ℂ E c) = algebraMap ℂ E c :=
    ((FormalLog.turn L).restrictScalars ℂ).commutes c
  simp only [variation,map_mul,hc,mul_sub]

private theorem common_top (f : Module →ₗ[K] E) (hf : connection.IsSolution f)
    (hne : f ≠ 0) :
    ∃ (n : ℕ) (c : E), c ≠ 0 ∧
      ∀ x, (variation σ)^[n] (f x) = c*basisFunctionals 2 x := by
  obtain ⟨a,ha⟩ := constant_expansion f hf
  have h0 (x) : f x = algebraMap ℂ E (a 0)*basisFunctionals 0 x +
      algebraMap ℂ E (a 1)*basisFunctionals 1 x +
      algebraMap ℂ E (a 2)*basisFunctionals 2 x := by
    simpa [Fin.sum_univ_succ,add_assoc] using ha x
  have hb0 (x) : variation σ (basisFunctionals 0 x) = basisFunctionals 1 x :=
    DFunLike.congr_fun (variation_next (0 : Fin 2)) x
  have hb1 (x) : variation σ (basisFunctionals 1 x) = basisFunctionals 2 x :=
    DFunLike.congr_fun (variation_next (1 : Fin 2)) x
  have hb2 (x) : variation σ (basisFunctionals 2 x) = 0 :=
    DFunLike.congr_fun variation_last x
  have h1 (x) : variation σ (f x) = algebraMap ℂ E (a 0)*basisFunctionals 1 x +
      algebraMap ℂ E (a 1)*basisFunctionals 2 x := by
    rw [h0]
    simp only [variation_add,variation_complex_mul,hb0,hb1,hb2,mul_zero,add_zero]
  have h2 (x) : (variation σ)^[2] (f x) =
      algebraMap ℂ E (a 0)*basisFunctionals 2 x := by
    rw [Function.iterate_succ_apply',Function.iterate_one,h1]
    simp only [variation_add,variation_complex_mul,hb1,hb2,mul_zero,add_zero]
  by_cases ha0 : a 0 = 0
  · by_cases ha1 : a 1 = 0
    · have ha2 : a 2 ≠ 0 := by
        intro ha2
        apply hne
        ext x
        simp [h0,ha0,ha1,ha2]
      refine ⟨0,algebraMap ℂ E (a 2),
        (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr ha2,?_⟩
      intro x
      simpa only [Function.iterate_zero_apply,ha0,ha1,map_zero,zero_mul,zero_add] using h0 x
    · refine ⟨1,algebraMap ℂ E (a 1),
        (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr ha1,?_⟩
      intro x
      simpa only [Function.iterate_one,ha0,map_zero,zero_mul,zero_add] using h1 x
  · exact ⟨2,algebraMap ℂ E (a 0),
      (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr ha0,h2⟩

private def seedFunctional : Module →ₗ[K] E :=
  FifthFrobenius.SeedFunctional.logExpansion.toLinearMap.comp
    ((formalJetMap (PowerSeries.mk QuarticJet.primary)).range.subtype.comp
      (minimalOperatorEquiv QuarticJet.least_rational
        QuarticJet.Frobenius.rationalOperator_annihilates
        QuarticJet.Frobenius.rationalOperator_leading_ne_zero).toLinearMap)

private theorem seedFunctional_injective : Function.Injective seedFunctional :=
  FifthFrobenius.SeedFunctional.logExpansion.injective.comp
    (Subtype.val_injective.comp
      (minimalOperatorEquiv QuarticJet.least_rational
        QuarticJet.Frobenius.rationalOperator_annihilates
        QuarticJet.Frobenius.rationalOperator_leading_ne_zero).injective)

private theorem seedFunctional_monomial (n : ℕ) :
    seedFunctional (Submodule.Quotient.mk (Finsupp.single n (1 : K))) =
      FifthFrobenius.embedQ
        ((PowerSeries.derivative ℚ)^[n] (PowerSeries.mk QuarticJet.primary)) := by
  simp only [seedFunctional,LinearMap.comp_apply]
  change FifthFrobenius.SeedFunctional.logExpansion
    (formalJetMap (PowerSeries.mk QuarticJet.primary) (Finsupp.single n 1)) = _
  rw [formalJetMap,Finsupp.linearCombination_single,one_smul]
  exact FifthFrobenius.SeedFunctional.logExpansion_series _

private theorem expand_seed :
    FifthFrobenius.embedQ (PowerSeries.mk QuarticJet.primary) =
      QuarticJet.Frobenius.embed QuarticJet.f₀ := by
  change QuarticJet.Frobenius.embed
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk QuarticJet.primary)) = _
  apply congrArg QuarticJet.Frobenius.embed
  ext n
  simp [QuarticJet.primary,QuarticJet.f₀]

private theorem derivative_two (f : E) (n : ℕ) :
    (Dlog^[n]) (2*f) = 2*(Dlog^[n]) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Derivation.leibniz]
    have h2 : Dlog (2 : E) = 0 := by
      rw [show (2 : E) = (2 : ℕ) • (1 : E) by simp]
      rw [map_nsmul,Derivation.map_one_eq_zero,nsmul_zero]
    simp only [h2,smul_eq_mul,mul_zero,add_zero,Function.iterate_succ_apply']

private theorem top_eq_twice_seed : basisFunctionals 2 = (2 : E) • seedFunctional := by
  have hn (n : ℕ) :
      basisFunctionals 2 (Submodule.Quotient.mk (Finsupp.single n (1 : K))) =
        2*seedFunctional (Submodule.Quotient.mk (Finsupp.single n (1 : K))) := by
    rw [solution_monomial (basisFunctionals_solution 2),basisFunctionals_value]
    change (Dlog^[n]) ((variation σ)^[2] QuarticJet.Frobenius.logarithmicSolution) = _
    rw [QuarticJet.Frobenius.second_variation,← expand_seed,derivative_two,
      FifthFrobenius.SeedFunctional.embedQ_iterate,seedFunctional_monomial]
  apply LinearMap.ext
  intro x
  obtain ⟨P,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction P using Finsupp.induction with
  | zero => simp
  | @single_add n a P _ _ ih =>
    rw [show (Finsupp.single n a + P) = a • Finsupp.single n 1 + P by simp]
    simp only [Submodule.Quotient.mk_add,Submodule.Quotient.mk_smul,map_add,
      LinearMap.smul_apply,ih]
    rw [(basisFunctionals 2).map_smul,seedFunctional.map_smul,hn]
    simp only [Algebra.smul_def,map_ofNat]
    ring

private theorem top_functional_injective : Function.Injective (basisFunctionals 2) := by
  rw [top_eq_twice_seed]
  intro x y h
  apply seedFunctional_injective
  exact mul_left_cancel₀ (by norm_num : (2 : E) ≠ 0) h

/-- Simplicity of the actual ordinary quartic minimal module over `ℚ(z)`,
deduced from its complete logarithmic solution system and faithful top variation. -/
theorem quartic_simple : connection.Simple :=
  full_solutions.simple_of_top_variation σ (basisFunctionals 2)
    top_functional_injective common_top

theorem seed_constituent : connection.IsSubquotientOf
    (HarmonicPeriods.formalDerivativeConnection (PowerSeries.mk QuarticJet.primary)) := by
  let e := minimalOperatorEquiv QuarticJet.least_rational
    QuarticJet.Frobenius.rationalOperator_annihilates
    QuarticJet.Frobenius.rationalOperator_leading_ne_zero
  apply Connection.IsSubquotientOf.of_factor e.toLinearMap LinearMap.id
    (minimalOperatorEquiv_horizontal QuarticJet.least_rational
      QuarticJet.Frobenius.rationalOperator_annihilates
      QuarticJet.Frobenius.rationalOperator_leading_ne_zero) (fun _ => rfl)
  · rw [LinearMap.ker_eq_bot.mpr e.injective]
    exact bot_le
  · exact Function.surjective_id

end
end BinomialPowerSums.QuarticFrobenius
