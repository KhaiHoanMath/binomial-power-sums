import BinomialPowerSums.SeedMixtureMultiplicity
import BinomialPowerSums.MixedCompanionGermFields

/-!
# Linear independence modulo the rational parameter field

For each label choose an arbitrary linearly independent family of
rational recurrence germs. For a fixed label the values are algebraically
independent, so the constant independence needed for the multiplicity
argument holds modulo ℂ(z). This tests one label at a time.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets LucasRelations MixedCompanionGermFields
  RationalGermDerivativeFields Filter
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- The rational parameter field as a linear subspace. -/
abbrev ground : Submodule K L := (⊥ : IntermediateField K L).toSubalgebra.toSubmodule

theorem ground_one : (1 : L) ∈ ground := (⊥ : IntermediateField K L).one_mem

theorem ground_stable : ComplexSeed.ambient.Stable ground := by
  intro x hx
  obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp (show x ∈ (⊥ : IntermediateField K L) from hx)
  obtain ⟨b,hb⟩ := stable_ratfunc a
  exact IntermediateField.mem_bot.mpr ⟨b,hb.symm⟩

abbrev reducedConnection := ComplexSeed.ambient.quotient ground ground_stable

theorem solutions_eq_span (f : Label) : f.solutions = germSpan f.companion := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro u hu
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    cases f with
    | ordinary s =>
      obtain ⟨a,rfl⟩ := hu
      refine ⟨a,?_⟩
      let v := ∑ j, a j • (Label.ordinary s).companion j
      have he : (v : SequenceGerm) = ∑ j, a j •
          ((Label.ordinary s).companion j : SequenceGerm) := by
        change (Germ.coeRingHom atTop (R := ℚ)) (∑ j, a j • (Label.ordinary s).companion j) = _
        rw [map_sum]
        rfl
      refine Eq.trans he.symm ?_
      apply Germ.coe_eq.mpr
      filter_upwards with n
      exact Finset.sum_apply n _ _
    | alternating s =>
      obtain ⟨a,rfl⟩ := hu
      refine ⟨a,?_⟩
      let v := ∑ j, a j • (Label.alternating s).companion j
      have he : (v : SequenceGerm) = ∑ j, a j •
          ((Label.alternating s).companion j : SequenceGerm) := by
        change (Germ.coeRingHom atTop (R := ℚ)) (∑ j, a j • (Label.alternating s).companion j) = _
        rw [map_sum]
        rfl
      refine Eq.trans he.symm ?_
      apply Germ.coe_eq.mpr
      filter_upwards with n
      exact Finset.sum_apply n _ _
  · rintro _ ⟨j,rfl⟩
    exact f.companion_mem j

variable {ι : Type*}

theorem single_label_independent (f : Label) [Fintype ι] (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ f.solutions)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) :
    AlgebraicIndependent K (fun i => series (U i)) := by
  rw [solutions_eq_span] at hu
  exact series_independent_of_germs f.companion (companions_independent f) U hu hi

/-- The only independence condition on the input rows. -/
def IndependentGerms (g : ι → Label) (U : ι → ℕ → ℚ) : Prop :=
  ∀ f : Label, LinearIndependent ℚ (fun i : {i // g i = f} => (U i.val : SequenceGerm))

theorem independent_values (g : ι → Label) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (g i).solutions) (hi : IndependentGerms g U)
    (s : Finset ι) :
    IndependentValues s g (fun i => evaluate ground (g i) (U i)) := by
  intro t _ f hf a h
  let e (i : t) : {i // g i = f} := ⟨i.val,hf i.val i.prop⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun i : {i // g i = f} => i.val) h)
  have hU : AlgebraicIndependent K (fun i : t => series (U i.val)) :=
    single_label_independent f (fun i : t => U i.val)
      (fun i => by rw [← hf i.val i.prop]; exact hu i.val) ((hi f).comp e he)
  have hz : ground.mkQ (∑ i ∈ t, RatFunc.C (a i) • series (U i)) = 0 := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [map_smul,evaluate_all ground ground_stable ground_one _ _ (hu i)]
    rfl
  have hm : (∑ i ∈ t, RatFunc.C (a i) • series (U i)) ∈ (⊥ : IntermediateField K L) :=
    (Submodule.Quotient.mk_eq_zero ground).mp hz
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp hm
  have h0 := Coincident.affine_relation hU (fun i : t => RatFunc.C (a i.val)) b (by
    rw [Finset.sum_coe_sort t (fun i => (RatFunc.C (a i) : L) * series (U i))]
    simpa only [Algebra.smul_def] using hb.symm)
  intro i hi
  exact RatFunc.C_injective (by simpa only [map_zero] using h0 ⟨i,hi⟩)

/-- The evaluations modulo ℂ(z) jointly embed the full direct sum of
simple modules, with arbitrary independent rational germs per label. -/
theorem independent_evaluations (g : ι → Label) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (g i).solutions) (hi : IndependentGerms g U)
    (s : Finset ι) (x : ∀ i, block (g i))
    (h : (∑ i ∈ s, evaluate ground (g i) (U i) (x i)) = 0) : ∀ i ∈ s, x i = 0 :=
  independent_images g s x reducedConnection (fun i => evaluate ground (g i) (U i))
    (fun i => evaluate_horizontal ground ground_stable ground_one _ _ (hu i))
    (independent_values g U hu hi s) h

end
end BinomialPowerSums.SeedMixture
