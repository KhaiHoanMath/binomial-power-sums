import BinomialPowerSums.FifthCompanionShiftedJets
import BinomialPowerSums.QuarticRepresentativeSpanClassification
import BinomialPowerSums.FifthFrobeniusBlock
import BinomialPowerSums.FifthCompanionOrder
import BinomialPowerSums.QuarticFifthRelativeMixedDerivativeField
import BinomialPowerSums.FifthCompanionSpanFields
import BinomialPowerSums.CubicQuarticDixonDerivativeBase
import BinomialPowerSums.QuarticRepresentativeDerivativeTower

-- SOURCE: BinomialPowerSums/FifthDerivativeSeparation.lean

/-!
# Separating a fifth-power summand by formal differentiation

A scalar equation of order at most three for one summand cuts out a
nonzero vector in the rank-four fifth connection. The preimage of a
differential subfield under the fifth evaluation map is a submodule
stable under the connection, since the defect is rational. Simplicity
recovers the entire fifth row and subtraction recovers the other row.
-/

namespace BinomialPowerSums.FifthDerivativeSeparation

open PeriodSubquotient RelativePeriodAlgebra FifthComplex FifthCompanionAffine
open CompanionJets FifthCompanionShifted Filter Set RationalGermDerivativeFields
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra FifthComplex.parameter
attribute [local instance] rationalDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 10000

local instance separationDifferential : Differential L := ⟨laurentD⟩

/-- Actual derivative fields of arbitrary sequences are stable. -/
theorem field_stable {ι : Type*} (U : ι → ℕ → ℚ) :
    ∀ x ∈ field U, laurentD x ∈ field U := by
  intro x hx
  refine deriv_adjoin_mem laurentD stable_ratfunc (le_refl (field U)) ?_ hx
  rintro _ ⟨⟨i,k⟩,rfl⟩
  rw [laurentD_jet]
  exact IntermediateField.subset_adjoin K _ ⟨(i,k+1),rfl⟩

theorem jet_sum (u v : ℕ → ℚ) (n : ℕ) :
    jet (u+v) n = jet u n + jet v n := by
  induction n with
  | zero =>
    have he : (PowerSeries.mk fun n => ((u+v) n : ℂ)) =
        (PowerSeries.mk fun n => (u n : ℂ)) + (PowerSeries.mk fun n => (v n : ℂ)) := by
      ext k
      simp
    simp only [jet,Function.iterate_zero_apply,he]
    exact map_add (HahnSeries.ofPowerSeries ℤ ℂ) _ _
  | succ n ih => rw [← laurentD_jet,ih,map_add,laurentD_jet,laurentD_jet]

theorem zero_jets (u : ℕ → ℚ) (hu : (u : SequenceGerm) = 0)
    (E : IntermediateField K L) (n : ℕ) : jet u n ∈ E := by
  let Z : Fin 0 → ℕ → ℚ := Fin.elim0
  apply jet_mem_of_germ_mem_span (v := Z) (by rw [hu]; exact Submodule.zero_mem _) n E.toSubalgebra
  intro i
  exact Fin.elim0 i

/-- One nonzero evaluation vector suffices over any differential subfield. -/
theorem recover (E : IntermediateField K L) (hd : ∀ x ∈ E, laurentD x ∈ E)
    (v : ℕ → ℚ) (hv : (v : SequenceGerm) ∈ (Label.ordinary 2).solutions)
    (w : FifthComplex.Module) (hw : w ≠ 0) (he : jetFunctional v w ∈ E) :
    ∀ n, jet v n ∈ E := by
  by_cases hz : (v : SequenceGerm) = 0
  · exact zero_jets v hz E
  have hn : ¬∀ᶠ n in atTop, v n = 0 := fun h => hz (Germ.coe_eq.mpr h)
  let W : Submodule K FifthComplex.Module :=
    E.toSubalgebra.toSubmodule.comap (jetFunctional v)
  have hW : connection.Stable W := by
    intro a ha
    obtain ⟨b,hb⟩ := representative_defect_rational v hv hn a
    change jetFunctional v (connection.deriv a) ∈ E
    rw [← sub_sub_cancel (laurentD (jetFunctional v a)) (jetFunctional v (connection.deriv a)),hb]
    exact E.sub_mem (hd _ ha) (E.algebraMap_mem b)
  have ht : W = ⊤ := by
    rcases FifthComplex.simple.2 W hW with h | h
    · have hmem : w ∈ W := he
      rw [h,Submodule.mem_bot] at hmem
      exact (hw hmem).elim
    · exact h
  intro n
  obtain ⟨b,hb⟩ := derivativeVector_correction v hv hn n
  rw [hb]
  refine E.add_mem ?_ (E.algebraMap_mem _)
  change derivativeVector n ∈ W
  rw [ht]
  trivial

/-- A scalar combination of order below four determines the fifth row. -/
theorem recover_short (E : IntermediateField K L) (hd : ∀ x ∈ E, laurentD x ∈ E)
    (v : ℕ → ℚ) (hv : (v : SequenceGerm) ∈ (Label.ordinary 2).solutions)
    {m : ℕ} (hm : m ≤ 3) (A : Fin (m+1) → K) (ha : A (Fin.last m) ≠ 0)
    (he : (∑ i, (A i : L) * jet v i.val) ∈ E) :
    ∀ n, jet v n ∈ E := by
  let e : Fin (m+1) → Fin 4 := Fin.castLE (by omega)
  let w : FifthComplex.Module := ∑ i, A i • Pi.single (e i) (1 : K)
  have hw : w ≠ 0 := by
    intro hz
    have h := congrFun hz (e (Fin.last m))
    have hinj : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun a : Fin 4 => a.val) h)
    simp only [w,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,hinj.eq_iff,
      smul_eq_mul,Pi.zero_apply] at h
    apply ha
    simpa using h
  refine recover E hd v hv w hw ?_
  simp only [w,map_sum,map_smul,jetFunctional_single]
  simp only [Algebra.smul_def]
  exact he

/-- Extract both derivative rows from the derivatives of their sum. -/
theorem separate (E : IntermediateField K L) (hd : ∀ x ∈ E, laurentD x ∈ E)
    (f : Label) (hf : f.order ≤ 3) (u v : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ f.solutions)
    (hv : (v : SequenceGerm) ∈ (Label.ordinary 2).solutions)
    (hs : ∀ n, jet (u+v) n ∈ E) :
    (∀ n, jet u n ∈ E) ∧ (∀ n, jet v n ∈ E) := by
  have hadd (n : ℕ) : jet u n + jet v n ∈ E := by rw [← jet_sum]; exact hs n
  have hV : ∀ n, jet v n ∈ E := by
    by_cases hz : (u : SequenceGerm) = 0
    · intro n
      simpa using E.sub_mem (hadd n) (zero_jets u hz E n)
    obtain ⟨m,hm,A,ha,h⟩ := common_jet_equation f
    obtain ⟨b,hb⟩ := h u hu (fun he => hz (Germ.coe_eq.mpr he))
    apply recover_short E hd v hv (hm.trans hf) A (ha.trans_ne one_ne_zero)
    have hsum : (∑ i, (A i : L)*(jet u i.val + jet v i.val)) ∈ E :=
      E.sum_mem fun i _ => E.mul_mem (E.algebraMap_mem _) (hadd _)
    simp only [mul_add,Finset.sum_add_distrib,hb] at hsum
    simpa using E.sub_mem hsum (E.algebraMap_mem b)
  exact ⟨fun n => by simpa using E.sub_mem (hadd n) (hV n),hV⟩

/-- Simultaneous separation, with no finiteness or independence assumption. -/
theorem field_of_sums {ι : Type*} (U V : ι → ℕ → ℚ)
    (hU : ∀ i, ∃ f : Label, f.order ≤ 3 ∧ (U i : SequenceGerm) ∈ f.solutions)
    (hV : ∀ i, (V i : SequenceGerm) ∈ (Label.ordinary 2).solutions) :
    field (U+V) = field U ⊔ field V := by
  have h (i : ι) : (∀ n, jet (U i) n ∈ field (U+V)) ∧
      (∀ n, jet (V i) n ∈ field (U+V)) := by
    obtain ⟨f,hf,hi⟩ := hU i
    exact separate _ (field_stable (U+V)) f hf _ _ hi (hV i)
      (fun n => IntermediateField.subset_adjoin K _ ⟨(i,n),rfl⟩)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    change jet (U i + V i) n ∈ field U ⊔ field V
    rw [jet_sum]
    exact (field U ⊔ field V).add_mem
      ((show field U ≤ field U ⊔ field V from le_sup_left)
        (IntermediateField.subset_adjoin K _ ⟨(i,n),rfl⟩))
      ((show field V ≤ field U ⊔ field V from le_sup_right)
        (IntermediateField.subset_adjoin K _ ⟨(i,n),rfl⟩))
  · apply sup_le
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨i,n⟩,rfl⟩
      exact (h i).1 n
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨i,n⟩,rfl⟩
      exact (h i).2 n

end
end BinomialPowerSums.FifthDerivativeSeparation


-- SOURCE: BinomialPowerSums/FifthTaylorCriterion.lean

/-!
# All rational Taylor solutions of the minimal fifth-power equation

The indicial polynomial at the Taylor point is 49 X^4. One constant
coefficient determines a solution without a recurrence hypothesis.
Normalizing transfers the result to every minimal seed annihilator.
-/

namespace BinomialPowerSums.FifthTaylorCriterion

open PowerSeries DifferentialBound DifferentialEquation Companions
open FifthLocal FifthFrobenius
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- All initial indices are retained. -/
theorem coefficient_criterion (u : ℕ → ℚ) :
    RationalOperatorAnnihilates rationalOperator (mk u) ↔
      RegularSingular.action seedRows u = 0 := by
  rw [rationalOperatorAnnihilates_iff_of_clear rationalOperator 1
    (ordinaryPolynomials (K := ℚ)) one_ne_zero (fun _ => by simp [rationalOperator])]
  have he : (∑ i : Fin 5, (ordinaryPolynomials (K := ℚ) i : PowerSeries ℚ)*
      ((PowerSeries.derivative ℚ)^[i.val]) (mk u)) =
      (FormalLog.operator seedFallingCoefficients (mk u,0)).1 := by
    change _ = ∑ i : Fin 5, (seedFallingCoefficients i : PowerSeries ℚ)*
      (FormalLog.fallingTheta i.val (mk u,0)).1
    simp_rw [FormalLog.fallingTheta_taylor]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← Polynomial.coe_X, ← Polynomial.coe_pow,
      ← Polynomial.coe_mul, seed_falling_to_ordinary]
  rw [he]
  have hc : FormalLog.coefficients (mk u,0) = (u,0) := by
    ext n <;> simp [FormalLog.coefficients]
  have h := congrArg Prod.fst
    (FormalLog.operator_coefficients seedFallingCoefficients seedRows seed_rows_polynomial
      (mk u,0))
  rw [hc] at h
  change (fun n => coeff n (FormalLog.operator seedFallingCoefficients (mk u,0)).1) =
    RegularSingular.action seedRows u + RegularSingular.logCorrection seedRows 0 at h
  rw [map_zero,add_zero] at h
  rw [← h]
  constructor
  · intro hz
    funext n
    rw [hz]
    simp
  · intro hz
    ext n
    simpa using congrFun hz n

theorem rational_formal_solutions (u : ℕ → ℚ) :
    RationalOperatorAnnihilates rationalOperator (mk u) ↔
      ∀ n, u n = u 0 * (ordinary 5 n : ℚ) := by
  rw [coefficient_criterion]
  let v := u 0 • (fun n => (ordinary 5 n : ℚ))
  have hv : RegularSingular.action seedRows v = 0 := by
    rw [show v = u 0 • (fun n => (ordinary 5 n : ℚ)) from rfl,
      map_smul,seed_coefficient_equation,smul_zero]
  constructor
  · intro hu
    have h : u = v := by
      refine RegularSingular.eq_of_initial_of_action seedRows 1 ?_ ?_ (hu.trans hv.symm)
      · intro n hn
        simp [seedRows,Nat.ne_of_gt (show 0 < n by omega)]
      · intro n hn
        have : n = 0 := by omega
        simp [v,this]
    exact fun n => congrFun h n
  · intro hu
    exact (congrArg (RegularSingular.action seedRows) (show u = v from funext hu)).trans hv

private theorem scaled_annihilates_iff {m : ℕ} (P : Fin (m+1) → RatFunc ℚ)
    (a : RatFunc ℚ) (ha : a ≠ 0) (s : Series) :
    RationalOperatorAnnihilates (fun i => a * P i) s ↔
      RationalOperatorAnnihilates P s := by
  have hne : (a : LaurentSeries ℚ) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective).mpr ha
  simp only [RationalOperatorAnnihilates,map_mul,mul_assoc,← Finset.mul_sum,
    mul_eq_zero,hne,false_or]

theorem minimal_formal_solutions (P : Fin 5 → RatFunc ℚ)
    (hp : RationalOperatorAnnihilates P fifthSeries)
    (hl : P (Fin.last 4) ≠ 0) (u : ℕ → ℚ) :
    RationalOperatorAnnihilates P (mk u) ↔
      ∀ n, u n = u 0 * (ordinary 5 n : ℚ) := by
  let P₁ (i : Fin 5) := (P (Fin.last 4))⁻¹ * P i
  let Q₁ (i : Fin 5) := (rationalOperator (Fin.last 4))⁻¹ * rationalOperator i
  have hq := rationalOperator_leading_ne_zero
  have hp₁ : P₁ (Fin.last 4) = 1 ∧
      RationalOperatorAnnihilates P₁ fifthSeries :=
    ⟨inv_mul_cancel₀ hl,(scaled_annihilates_iff P _ (inv_ne_zero hl) _).mpr hp⟩
  have hq₁ : Q₁ (Fin.last 4) = 1 ∧
      RationalOperatorAnnihilates Q₁ fifthSeries :=
    ⟨inv_mul_cancel₀ hq,(scaled_annihilates_iff rationalOperator _ (inv_ne_zero hq) _).mpr
      rationalOperator_annihilates⟩
  have he : P₁ = Q₁ := (existsUnique_monic_of_least FifthSeedOrder.least_rational).unique hp₁ hq₁
  rw [← scaled_annihilates_iff P _ (inv_ne_zero hl),
    show (fun i => (P (Fin.last 4))⁻¹ * P i) = Q₁ from he]
  exact (scaled_annihilates_iff rationalOperator _ (inv_ne_zero hq) _).trans (rational_formal_solutions u)

/-- The input of the canonical criterion holds for every minimal operator. -/
theorem minimal_seedSolutionSpan (P : Fin 5 → RatFunc ℚ)
    (hp : RationalOperatorAnnihilates P fifthSeries) (hl : P (Fin.last 4) ≠ 0) :
    SeedSolutionSpan (fun j : Fin 3 => ordinaryCompanion 5 j.val) P 0 := by
  intro u
  rw [minimal_formal_solutions P hp hl]
  constructor
  · intro hu
    refine ⟨![u 0,0,0],?_,?_⟩
    · intro j hj
      fin_cases j
      · exact Nat.zero_le _
      · exact False.elim (hj rfl)
      · exact False.elim (hj rfl)
    · intro n
      simpa [Fin.sum_univ_three] using hu n
  · rintro ⟨c,hc,hu⟩
    have hc1 : c 1 = 0 := by
      by_contra hn
      have h := hc 1 hn
      norm_num at h
    have hc2 : c 2 = 0 := by
      by_contra hn
      have h := hc 2 hn
      norm_num at h
    have h0 : u 0 = c 0 := by
      simpa [Fin.sum_univ_three,hc1,hc2] using hu 0
    intro n
    simpa [Fin.sum_univ_three,hc1,hc2,h0] using hu n

theorem seedSolutionSpan :
    SeedSolutionSpan (fun j : Fin 3 => ordinaryCompanion 5 j.val) rationalOperator 0 :=
  minimal_seedSolutionSpan _ rationalOperator_annihilates rationalOperator_leading_ne_zero

end
end BinomialPowerSums.FifthTaylorCriterion


-- SOURCE: BinomialPowerSums/QuarticFifthSpans.lean

/-!
# Fifth-power germ families over the full quartic derivative field

Change the fifth basis, restrict to a subfamily and independently shift its
derivative blocks, all over the actual quartic field inside Laurent series.
This works for arbitrary representatives of the rational germs.
-/

namespace BinomialPowerSums.QuarticFifthSpans

open CompanionJets Companions Filter Set RationalGermDerivativeFields
open QuarticRepresentativeDerivativeFields QuarticFifthAugmentedRelative
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "F5" => Label.solutions (Label.ordinary 2)
local notation "Q" => jetField QuarticJet.labels

local instance spansAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

theorem canonical_over_quartic :
    AlgebraicIndependent Q (fun p : Fin 3 × Fin 4 =>
      jet (ordinaryCompanion 5 p.1.val) p.2.val) := by
  have h := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp seventeen_laurent_jets_independent).2
  rw [quarticLaurentTuple_generates] at h
  exact h

theorem initial_over_quartic {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ F5)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) :
    AlgebraicIndependent Q (fun p : ι × Fin 4 => jet (U p.1) p.2.val) := by
  let x (i : ι) : F5 := ⟨(U i : SequenceGerm),hU i⟩
  have hx : LinearIndependent ℚ x := LinearIndependent.of_comp (F5).subtype hi
  obtain ⟨B,e,he,hB⟩ := FifthPartialRepresentatives.extend_to_basis x hx
  have rep (i : Fin 3) : ∃ u : ℕ → ℚ, (u : SequenceGerm) = (B i).val := by
    induction (B i).val using Germ.inductionOn with
    | _ u => exact ⟨u,rfl⟩
  choose W hW using rep
  have hspan : germSpan W = F5 := by
    change Submodule.span ℚ (range fun i => (W i : SequenceGerm)) = F5
    simp only [hW]
    change Submodule.span ℚ (range ((F5).subtype ∘ B)) = F5
    rw [range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top,
      Submodule.range_subtype]
  have hfull := CubicRepresentativeDerivativeFields.jets_independent_over_of_germ_span Q
    (fun j : Fin 3 => ordinaryCompanion 5 j.val) W 4 canonical_over_quartic
    (fun i => by rw [hspan]; exact (Label.ordinary 2).companion_mem i)
  have heprod : Function.Injective (fun p : ι × Fin 4 => (e p.1,p.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    exact Prod.ext (he (congrArg (fun q : Fin 3 × Fin 4 => q.1) h))
      (congrArg (fun q : Fin 3 × Fin 4 => q.2) h)
  have hv := hfull.comp (fun p : ι × Fin 4 => (e p.1,p.2)) heprod
  apply CubicRepresentativeDerivativeFields.jets_independent_over_of_germ_span Q
    (fun i => W (e i)) U 4 hv
  intro i
  have hg : (W (e i) : SequenceGerm) = (U i : SequenceGerm) :=
    (hW (e i)).trans (congrArg Subtype.val (hB i))
  rw [hg]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- Independent shifts are allowed even after the complete quartic extension. -/
theorem shifted_over_quartic {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ F5)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) (k : ι → ℕ) :
    AlgebraicIndependent Q (fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val)) := by
  let E := jetField QuarticJet.labels
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  apply independent_of_mem_adjoin (initial_over_quartic U hU hi)
  rintro ⟨i,n⟩
  let T := Algebra.adjoin E (range fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val))
  have hle : Algebra.adjoin K (range fun j : Fin 4 => jet (U i) (k i+j.val)) ≤
      T.restrictScalars K := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin (R := E) (A := L)
      (s := range fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val)) ⟨(i,j),rfl⟩
  exact hle (FifthCompanionShifted.jet_mem_shifted_algebra (U i) (hU i)
    (fun hz => hi.ne_zero i (Germ.coe_eq.mpr hz)) (k i) n.val)

end
end BinomialPowerSums.QuarticFifthSpans


-- SOURCE: BinomialPowerSums/QuarticFifthMixtures.lean

/-!
# Quartic and fifth-power mixtures

Only the sums are observed. Each projection contributes the degree
of its own germ span, even for a single row or dependent lists.
-/

namespace BinomialPowerSums.QuarticFifthSpans

open CompanionJets Filter Set RationalGermDerivativeFields
open QuarticRepresentativeDerivativeFields
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "F5" => Label.solutions (Label.ordinary 2)

local notation "Q" => jetField QuarticJet.labels

local instance mixtureAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

/-- The two ranks refer to separate projections of the input. -/
def degree {ι κ : Type*} (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) :=
  spanDegree U + 4*germRank W

theorem degree_eq_ranks {ι κ : Type*} [Fintype ι] (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    degree U W = (3*germRank U - if (seed : SequenceGerm) ∈ germSpan U then 1 else 0)
      + 4*germRank W := by
  rw [degree,spanDegree_eq_rank_formula U hU]

/-- Rational fifth-power coordinates that are independent over the full
quartic field. The four consecutive derivatives may start at any level. -/
theorem fifth_coordinates_over {ι : Type*} [Fintype ι]
    (W : ι → ℕ → ℚ) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) (k : Fin (germRank W) → ℕ) :
    ∃ x : Fin (4*germRank W) → L, AlgebraicIndependent Q x ∧
      IntermediateField.adjoin K (range x) = field W := by
  obtain ⟨Y,hY,hi,hs⟩ := FifthPartialRepresentatives.exists_independent_spanning_family W hW
  let e : Fin (4*germRank W) ≃ Fin (germRank W) × Fin 4 :=
    (finCongr (Nat.mul_comm 4 (germRank W))).trans finProdFinEquiv.symm
  let y := fun p : Fin (germRank W) × Fin 4 => jet (Y p.1) (k p.1+p.2.val)
  have hx : AlgebraicIndependent Q (y ∘ e) :=
    (shifted_over_quartic Y hY hi k).comp e e.injective
  refine ⟨y ∘ e,hx,?_⟩
  rw [range_comp,e.surjective.range_eq,image_univ]
  exact (FifthPartialRepresentatives.shifted_jets_generate Y hY hi k).trans
    (field_eq_of_germSpan_eq Y W hs)

theorem compositum_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V)
    (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    HasCoordinates (field U ⊔ field W) (degree U W) := by
  obtain ⟨x,hx,hxgen⟩ := family_coordinates U hU
  obtain ⟨y,hy,hygen⟩ := fifth_coordinates_over W hW 0
  have hm (i : Fin (spanDegree U)) : x i ∈ Q := by
    apply family_field_le_full U hU
    rw [← hxgen]
    exact IntermediateField.subset_adjoin K _ (mem_range_self i)
  rw [sup_comm]
  exact coordinates_union_of_relative (R := K) (A := L) Q (field U) (field W)
    x y hx hy hm hxgen hygen

theorem separate_fields {ι : Type*} (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    field (U+W) = field U ⊔ field W :=
  FifthDerivativeSeparation.field_of_sums U W (fun i => ⟨.ordinary 1,by decide,hU i⟩) hW

theorem mixture_coordinates {ι : Type*} [Fintype ι] (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    HasCoordinates (field (U+W)) (degree U W) := by
  rw [separate_fields U W hU hW]
  exact compositum_coordinates U W hU hW

theorem mixture_trdeg {ι : Type*} [Fintype ι] (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    Algebra.trdeg K (field (U+W)) = degree U W :=
  (mixture_coordinates U W hU hW).trdeg

local instance mixtureFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

theorem mixture_rational {ι : Type*} [Fintype ι] (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    Nonempty (FractionRing (MvPolynomial (Fin (degree U W)) K) ≃ₐ[K] field (U+W)) :=
  (mixture_coordinates U W hU hW).rational

end
end BinomialPowerSums.QuarticFifthSpans


-- SOURCE: BinomialPowerSums/QuarticFifthMixtureTower.lean

/-!
# Successive derivative bases of quartic and fifth-power sums

The projected rank formula determines the exact block length for each
observed sum. Only derivatives of these sums enter the basis.
-/

namespace BinomialPowerSums.QuarticFifthSpans

open CompanionJets Filter Set RationalGermDerivativeFields
open QuarticRepresentativeDerivativeFields
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "F5" => Label.solutions (Label.ordinary 2)

local instance mixtureTowerAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def prefixDegree {ι : Type} (U W : ι → ℕ → ℚ) (s : Set ι) :=
  degree (subfamily U s) (subfamily W s)

theorem prefix_trdeg {ι : Type} [Fintype ι] (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (s : Set ι) :
    Algebra.trdeg K (field (subfamily (U+W) s)) = prefixDegree U W s :=
  mixture_trdeg (subfamily U s) (subfamily W s) (fun i => hU i.val) (fun i => hW i.val)

def stepLength {ι : Type} (U W : ι → ℕ → ℚ)
    (ord : ι → ℕ) (i : ι) : ℕ :=
  prefixDegree U W {j | ord j ≤ ord i} - prefixDegree U W {j | ord j < ord i}

/-- The degree formula applies before and after each mixture,
retaining all previous derivatives in the base field. -/
theorem exact_increments {ι : Type} [Fintype ι]
    (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    Increments K (fun i => jet ((U+W) i)) ord (stepLength U W ord) := by
  classical
  intro i
  let E : IntermediateField K L := previous K (fun j => jet ((U+W) j)) ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet ((U+W) i)))
  have hE : Algebra.trdeg K E = prefixDegree U W {j | ord j < ord i} := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet ((U+W) j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact prefix_trdeg U W hU hW _
  have he : T.restrictScalars K = field (subfamily (U+W) {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows (U+W) ord hinj i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) =
      prefixDegree U W {j | ord j ≤ ord i} := by
    rw [he]
    exact prefix_trdeg U W hU hW _
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

theorem successive_jets_independent {ι : Type} [Fintype ι]
    (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    AlgebraicIndependent K (fun z : Σ i, Fin (stepLength U W ord i) =>
      jet ((U+W) z.1) z.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := fun i => jet ((U+W) i)) (ord := ord) (s := stepLength U W ord) (D := laurentD)
    (exact_increments U W hU hW ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet ((U+W) i) k)

/-- Complete initial-derivative transcendence bases for arbitrary finite
dependent families in every injective ordering of the observed sums. -/
theorem successive_transcendenceBasis {ι : Type} [Fintype ι]
    (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    IsTranscendenceBasis K (initialTuple K (fun i => jet ((U+W) i)) (stepLength U W ord)) :=
  CompanionJets.Increments.basis («K» := K) («L» := L)
    (y := fun i => jet ((U+W) i)) (ord := ord) (s := stepLength U W ord) (D := laurentD)
    (exact_increments U W hU hW ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet ((U+W) i) k)

theorem sum_lengths {ι : Type} [Fintype ι]
    (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    (∑ i, stepLength U W ord i) = prefixDegree U W Set.univ := by
  have h := (exact_increments U W hU hW ord hinj).total hinj
  have ht := prefix_trdeg U W hU hW Set.univ
  rw [subfamily_field] at ht
  exact_mod_cast h.symm.trans ht

end
end BinomialPowerSums.QuarticFifthSpans
