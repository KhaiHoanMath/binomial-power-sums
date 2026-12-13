import BinomialPowerSums.FifthComplexSpan
import BinomialPowerSums.FrobeniusSimplicity
import BinomialPowerSums.HigherSeedPairs
import BinomialPowerSums.LogarithmicDerivativePairs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Arbitrary derivative pairs and shifted bases of the fifth-power seed

Every two distinct derivatives of the actual fifth-power generating
series are algebraically independent over ℂ(z). The proof transfers a
putative rational proportionality through the injective seed evaluation
to the first logarithmic origin solution, where clearing powers of the
local parameter gives a contradiction in the constant coefficient.

Simplicity also makes any four consecutive derivatives a linear basis
of the actual derivative span. These four derivatives generate the field
of all seed derivatives. This is a field-generation statement; joint
algebraic independence of the four generators remains a separate problem.
-/

namespace BinomialPowerSums.PeriodSubquotient.Connection

open scoped Differential
noncomputable section

variable {K V : Type*} [Field K] [Differential K]
  [AddCommGroup V] [Module K V] {D : Connection K V}

private theorem prefix_stable (v : V) (n : ℕ)
    (htop : (D.deriv^[n]) v ∈
      Submodule.span K (Set.range (fun i : Fin n => (D.deriv^[i.val]) v))) :
    D.Stable (Submodule.span K (Set.range (fun i : Fin n => (D.deriv^[i.val]) v))) := by
  let S := Submodule.span K (Set.range (fun i : Fin n => (D.deriv^[i.val]) v))
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [← Function.iterate_succ_apply' D.deriv i.val v]
    change (D.deriv^[i.val+1]) v ∈ _
    by_cases he : i.val+1 = n
    · rw [he]
      exact htop
    · exact Submodule.subset_span ⟨⟨i.val+1,by have := i.isLt; omega⟩,rfl⟩
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul a x hx hd =>
    rw [D.leibniz]
    exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hd)

/-- Before reaching the full dimension, the next derivative lies
outside the span of all earlier derivatives. -/
theorem Simple.iterate_not_mem_prefix (hD : D.Simple) {v : V} (hv : v ≠ 0)
    {n : ℕ} (hn : n < Module.finrank K V) :
    (D.deriv^[n]) v ∉
      Submodule.span K (Set.range (fun i : Fin n => (D.deriv^[i.val]) v)) := by
  intro ht
  let S := Submodule.span K (Set.range (fun i : Fin n => (D.deriv^[i.val]) v))
  by_cases hzero : n = 0
  · subst n
    apply hv
    simpa using ht
  have hvS : v ∈ S := Submodule.subset_span ⟨⟨0,by omega⟩,rfl⟩
  rcases hD.2 S (prefix_stable v n ht) with hz | hz
  · rw [hz,Submodule.mem_bot] at hvS
    exact hv hvS
  · have hr := finrank_le_of_span_eq_top hz
    simp only [Fintype.card_fin] at hr
    exact hn.not_ge hr

/-- The first `n` derivatives of a nonzero vector are independent
whenever `n` does not exceed the module dimension. -/
theorem Simple.initial_iterates_independent (hD : D.Simple) {v : V} (hv : v ≠ 0)
    (n : ℕ) (hn : n ≤ Module.finrank K V) :
    LinearIndependent K (fun i : Fin n => (D.deriv^[i.val]) v) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    apply linearIndependent_finSucc'.mpr
    constructor
    · exact ih (by omega)
    · exact hD.iterate_not_mem_prefix hv (by omega)

end
end BinomialPowerSums.PeriodSubquotient.Connection

namespace BinomialPowerSums.FifthComplex

open CompanionJets PrimeJet LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- The concrete fifth-power jet agrees with the canonical seed-family jet. -/
theorem complexJet_eq_seedJet (k : ℕ) :
    complexJet k = jet ((Label.ordinary 2).companion (Label.ordinary 2).seedIndex) k := by
  unfold complexJet complexSeed jet
  congr 2
  ext n
  simp [FifthLocal.fifthSeries,Label.companion,Label.seedIndex,
    Companions.ordinaryCompanion_zero]

end
end BinomialPowerSums.FifthComplex

namespace BinomialPowerSums.FifthComplex

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra
open CompanionJets PrimeJet LucasRelations
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

local instance : Differential L := ⟨laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

private def jetVector (n : ℕ) : Module :=
  (connection.deriv^[n]) (Pi.single 0 1)

private theorem seedMap_jetVector (n : ℕ) : seedMap (jetVector n) = complexJet n := by
  induction n with
  | zero => exact seedMap_single 0
  | succ n ih =>
    rw [jetVector,Function.iterate_succ_apply',← seedMap_horizontal]
    change laurentD (seedMap (jetVector n)) = complexJet (n+1)
    rw [ih,complexJet_succ]

private def firstLogFunctional : Module →ₗ[K] E :=
  Connection.extendFunctional rationalBasis (FifthFrobenius.Full.basisFunctionals 2)

private theorem firstLogFunctional_solution : connection.IsSolution firstLogFunctional :=
  Connection.extend_solution FifthFrobenius.Full.connection rationalBasis
    (FifthFrobenius.Full.basisFunctionals_solution 2)

private def firstLogPair : FormalLog.Pair ℂ :=
  (PowerSeries.map (Rat.castHom ℂ)
    (2*FifthFrobenius.solution 2+6*FifthFrobenius.solution 3),6*complexSeed)

private theorem firstLogFunctional_zero : firstLogFunctional (Pi.single 0 1) =
    FormalLog.realizePair firstLogPair := by
  rw [firstLogFunctional,Connection.extendFunctional_single,rationalBasis_monomial]
  simp only [Fin.val_zero]
  rw [FifthFrobenius.Full.basisFunctionals_value]
  have hseed : FifthFrobenius.solution 3 = FifthLocal.fifthSeries := rfl
  have hvar : (variation QuarticJet.Frobenius.monodromy)^[2]
      FifthFrobenius.logarithmicSolution =
      2*FifthFrobenius.embedQ (FifthFrobenius.solution 2) +
        6*FifthFrobenius.embedQ (FifthFrobenius.solution 3) +
        6*FifthFrobenius.embedQ (FifthFrobenius.solution 3)*
          QuarticJet.Frobenius.logarithm := by
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,variation,
      FifthFrobenius.logarithmicSolution,FifthFrobenius.realize,map_sub,map_add,map_mul,
      map_pow,map_one,FifthFrobenius.monodromy_embedQ,
      QuarticJet.Frobenius.monodromy_logarithm]
    ring
  change (variation QuarticJet.Frobenius.monodromy)^[2]
    FifthFrobenius.logarithmicSolution = _
  rw [hvar]
  simp only [FormalLog.realizePair,firstLogPair,FifthFrobenius.embedQ,
    RingHom.comp_apply,map_add,map_mul,map_ofNat,complexSeed,hseed]

private theorem firstLogFunctional_jetVector (n : ℕ) :
    firstLogFunctional (jetVector n) =
      (QuarticJet.Frobenius.logDerivative^[n]) (FormalLog.realizePair firstLogPair) := by
  induction n with
  | zero => exact firstLogFunctional_zero
  | succ n ih =>
    rw [jetVector,Function.iterate_succ_apply',← firstLogFunctional_solution]
    change QuarticJet.Frobenius.logDerivative (firstLogFunctional (jetVector n)) = _
    rw [ih,Function.iterate_succ_apply']

private theorem complexSeed_derivative_constant_ne_zero (n : ℕ) :
    PowerSeries.constantCoeff ((PowerSeries.derivative ℂ)^[n] complexSeed) ≠ 0 := by
  rw [PowerSeries.constantCoeff_iterate_derivative]
  apply mul_ne_zero
  · exact_mod_cast Nat.factorial_ne_zero n
  · simp only [complexSeed,PowerSeries.coeff_map,FifthLocal.fifthSeries,PowerSeries.coeff_mk]
    change (((ordinary 5 n : ℕ) : ℚ) : ℂ) ≠ 0
    exact_mod_cast (ordinary_pos 5 n).ne'

private theorem derivative_six_seed (n : ℕ) :
    ((PowerSeries.derivative ℂ)^[n]) (6*complexSeed) =
      6*((PowerSeries.derivative ℂ)^[n]) complexSeed := by
  have h6 : PowerSeries.derivative ℂ (6 : ℂ⟦X⟧) = 0 :=
    Derivation.map_natCast _ 6
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih,Derivation.leibniz,h6,
      smul_eq_mul,mul_zero,add_zero]

private theorem firstLogFunctional_smul (a : K) (v : Module) :
    firstLogFunctional (a • v) = algebraMap K E a*firstLogFunctional v := by
  change (∑ i, algebraMap K E ((a • v) i)*
      FifthFrobenius.Full.basisFunctionals 2 (rationalBasis i)) =
    algebraMap K E a*(∑ i, algebraMap K E (v i)*
      FifthFrobenius.Full.basisFunctionals 2 (rationalBasis i))
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

/-- No two distinct derivatives of the actual fifth-power seed are
proportional over the rational-function field. -/
theorem no_rational_two_derivative_relation {k l : ℕ} (hkl : k < l) (a : K) :
    complexJet l ≠ (a : L)*complexJet k := by
  intro he
  let fk := ((PowerSeries.derivative ℂ)^[k]) complexSeed
  let fl := ((PowerSeries.derivative ℂ)^[l]) complexSeed
  let b := fl*fk⁻¹
  have hk : PowerSeries.constantCoeff fk ≠ 0 := complexSeed_derivative_constant_ne_zero k
  have hb : fl = b*fk := by
    dsimp only [b]
    rw [mul_assoc,PowerSeries.inv_mul_cancel fk hk,mul_one]
  have hkn : emb fk ≠ 0 := by
    change complexJet k ≠ 0
    rw [complexJet_eq_seedJet]
    exact seed_jet_ne_zero _ _
  have hab : (a : L) = emb b := by
    apply mul_right_cancel₀ hkn
    rw [← map_mul,← hb]
    exact he.symm
  have hv : jetVector l = a • jetVector k := by
    apply seedMap_injective
    rw [map_smul,seedMap_jetVector,seedMap_jetVector,Algebra.smul_def]
    exact he
  have hy := congrArg firstLogFunctional hv
  rw [firstLogFunctional_smul,firstLogFunctional_jetVector,
    firstLogFunctional_jetVector] at hy
  change (QuarticJet.Frobenius.logDerivative^[l]) (FormalLog.realizePair firstLogPair) =
    QuarticJet.Frobenius.coefficient (a : L)*
      (QuarticJet.Frobenius.logDerivative^[k]) (FormalLog.realizePair firstLogPair) at hy
  rw [hab] at hy
  apply FormalLog.no_common_taylor_derivative_ratio firstLogPair _ hkl b _ hy
  · change PowerSeries.constantCoeff (6*complexSeed) ≠ 0
    simpa only [map_mul,map_ofNat,Function.iterate_zero_apply] using
      mul_ne_zero (by norm_num : (6 : ℂ) ≠ 0) (complexSeed_derivative_constant_ne_zero 0)
  · change ((PowerSeries.derivative ℂ)^[l]) (6*complexSeed) =
      b*((PowerSeries.derivative ℂ)^[k]) (6*complexSeed)
    rw [derivative_six_seed,derivative_six_seed]
    change 6*fl = b*(6*fk)
    rw [hb]
    ring

/-- Every quotient of distinct seed derivatives is transcendental over ℂ(z). -/
theorem distinct_derivative_quotient_transcendental {k l : ℕ} (hkl : k ≠ l) :
    Transcendental K (complexJet l/complexJet k) := by
  intro ha
  by_cases hlt : k < l
  · have ha' := ha
    simp only [complexJet_eq_seedJet] at ha'
    obtain ⟨a,he⟩ := seed_jet_quotient_rational (.ordinary 2) k l ha'
    apply no_rational_two_derivative_relation hlt a
    simpa only [complexJet_eq_seedJet] using he
  · have ha' : IsAlgebraic K (complexJet k/complexJet l) := by
      simpa only [inv_div] using ha.inv
    simp only [complexJet_eq_seedJet] at ha'
    obtain ⟨a,he⟩ := seed_jet_quotient_rational (.ordinary 2) l k ha'
    apply no_rational_two_derivative_relation (by omega : l < k) a
    simpa only [complexJet_eq_seedJet] using he

/-- Any two distinct derivatives of the actual fifth-power generating
series are algebraically independent over ℂ(z), with no bound on the
derivative orders or on the gap between them. -/
theorem distinct_derivative_pairs_independent {k l : ℕ} (hkl : k ≠ l) :
    AlgebraicIndependent K ![complexJet k,complexJet l] := by
  have h := seed_jet_pair_of_transcendental_ratio (.ordinary 2) k l
    (by simpa only [← complexJet_eq_seedJet] using distinct_derivative_quotient_transcendental hkl)
  simpa only [← complexJet_eq_seedJet] using h

end
end BinomialPowerSums.FifthComplex

namespace BinomialPowerSums.FifthComplex

open PeriodSubquotient CompanionJets PrimeJet LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance] parameter
set_option backward.isDefEq.respectTransparency false

/-- Any four consecutive derivatives, at an arbitrary starting order,
are linearly independent over the complex rational-function field. -/
theorem shifted_derivatives_independent (k : ℕ) :
    LinearIndependent K (fun i : Fin 4 => complexJet (k+i.val)) := by
  have hm : complexJet k ∈ seedMap.range := by
    rw [seedMap_range]
    exact Submodule.subset_span ⟨k,rfl⟩
  obtain ⟨a,ha⟩ := hm
  have hne : a ≠ 0 := by
    intro hz
    have hj : complexJet k = 0 := by rw [← ha,hz,map_zero]
    rw [complexJet_eq_seedJet] at hj
    exact seed_jet_ne_zero _ _ hj
  have he (n : ℕ) : seedMap ((connection.deriv^[n]) a) = complexJet (k+n) := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply',← seedMap_horizontal,ih,complexJet_succ,Nat.add_assoc]
  have hi := simple.initial_iterates_independent hne 4 (by rw [rank_four])
  have h := hi.map' seedMap (LinearMap.ker_eq_bot.mpr seedMap_injective)
  simpa only [Function.comp_def,he] using h

/-- Every four consecutive derivatives span the whole actual derivative module. -/
theorem shifted_derivatives_span (k : ℕ) :
    Submodule.span K (Set.range (fun i : Fin 4 => complexJet (k+i.val))) =
      derivativeSpan := by
  let : FiniteDimensional K derivativeSpan :=
    FiniteDimensional.of_finrank_pos (by rw [derivativeSpan_rank]; decide)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨k+i.val,rfl⟩
  · rw [finrank_span_eq_card (shifted_derivatives_independent k),
      Fintype.card_fin,derivativeSpan_rank]

/-- Any four consecutive derivatives generate the field of all derivatives
of the actual fifth-power seed. -/
theorem four_consecutive_generate (k : ℕ) :
    IntermediateField.adjoin K (Set.range (fun i : Fin 4 => complexJet (k+i.val))) =
      IntermediateField.adjoin K (Set.range complexJet) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨k+i.val,rfl⟩
  · have hmodule : derivativeSpan ≤
        (IntermediateField.adjoin K
          (Set.range (fun i : Fin 4 => complexJet (k+i.val)))).toSubalgebra.toSubmodule := by
      rw [← shifted_derivatives_span k]
      apply Submodule.span_le.mpr
      exact fun _ h => IntermediateField.subset_adjoin K _ h
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    exact hmodule (Submodule.subset_span ⟨n,rfl⟩)

end
end BinomialPowerSums.FifthComplex
