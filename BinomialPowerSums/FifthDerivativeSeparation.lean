import BinomialPowerSums.FifthCompanionShiftedJets
import BinomialPowerSums.QuarticRepresentativeSpanClassification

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
