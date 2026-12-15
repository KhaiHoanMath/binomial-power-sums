import BinomialPowerSums.SeedMixtureLinearJets
import BinomialPowerSums.SeedMixtureSeparation
import BinomialPowerSums.SeedMixtureOrder

/-!
# Exact inhomogeneous differential order of a mixed observation

For one nonzero rational germ from each of finitely many distinct
labels the least order of an equation with rational right hand side is
the sum of the individual seed orders. The initial derivatives through
one less than this sum recover every component derivative by an affine
linear expression over ℂ(z).
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

theorem reduced_jet (u : ℕ → ℚ) (n : ℕ) :
    (reducedConnection.deriv^[n]) (ground.mkQ (series u)) = ground.mkQ (jet u n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,← laurentD_jet]; rfl

/-- All derivatives of a representative lie, modulo rational functions,
in the span of the initial d. -/
theorem in_initial (f : Label) (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ f.solutions)
    (S : Submodule K (L ⧸ ground))
    (hs : ∀ i : Fin f.order, ground.mkQ (jet u i.val) ∈ S)
    (n : ℕ) : ground.mkQ (jet u n) ∈ S := by
  rw [← evaluate_all ground ground_stable ground_one _ _ hu]
  rw [← (basis f).sum_repr (vector f n)]
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,basis_eq,evaluate_all ground ground_stable ground_one _ _ hu]
  exact Submodule.smul_mem _ _ (hs i)

variable {ι : Type*} [Fintype ι] (f : ι → Label) (hf : Function.Injective f)
  (U : ι → ℕ → ℚ) (hu : ∀ i, (U i : SequenceGerm) ∈ (f i).solutions)
  (hn : ∀ i, (U i : SequenceGerm) ≠ 0)

abbrev reducedSpan (u : ℕ → ℚ) := reducedConnection.cyclic (ground.mkQ (series u))

include hf hu

theorem projection_mem (i : ι) (n : ℕ) :
    ground.mkQ (jet (U i) n) ∈ reducedSpan (∑ j, U j) := by
  let T := reducedSpan (∑ j, U j)
  let S := T.comap ground.mkQ
  have hS : ComplexSeed.ambient.Stable S :=
    (ComplexSeed.ambient.horizontal_quotient ground ground_stable).comap_stable
      (fun _ h => reducedConnection.cyclic_stable _ h)
  have h1 : (1 : L) ∈ S := by
    change ground.mkQ 1 ∈ T
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr ground_one]
    exact T.zero_mem
  have hsum : (∑ j, series (U j)) ∈ S := by
    change (∑ j, jet (U j) 0) ∈ S
    rw [← jet_sum]
    change ground.mkQ (jet (∑ j, U j) 0) ∈ T
    exact Submodule.subset_span ⟨0,rfl⟩
  exact separate_subspace S hS h1 f hf U hu Finset.univ hsum i (Finset.mem_univ _) n

theorem reducedSpan_eq :
    reducedSpan (∑ j, U j) =
      Submodule.span K (Set.range (ground.mkQ ∘ derivatives f U (fun _ => 0))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change (reducedConnection.deriv^[n]) (ground.mkQ (series (∑ j, U j))) ∈ _
    rw [reduced_jet,jet_sum,map_sum]
    refine Submodule.sum_mem _ fun i _ => in_initial (f i) (U i) (hu i) _ (fun j => ?_) n
    exact Submodule.subset_span ⟨⟨i,j⟩,by simp [derivatives]⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact projection_mem f hf U hu i (0+j.val)

theorem reduced_finite : Module.Finite K (reducedSpan (∑ j, U j)) := by
  rw [reducedSpan_eq f hf U hu]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

include hn

theorem reduced_rank : Module.finrank K (reducedSpan (∑ j, U j)) =
    ∑ i, (f i).order := by
  have hi : IndependentGerms f U := by
    intro g
    let : Subsingleton {i // f i = g} :=
      ⟨fun a b => Subtype.ext (hf (a.prop.trans b.prop.symm))⟩
    exact (linearIndependent_subsingleton_index_iff _).mpr fun i => hn i.val
  rw [reducedSpan_eq f hf U hu,finrank_span_eq_card (reduced_independent f U hu hi _),
    Fintype.card_sigma]
  simp

/-- A nonzero rational differential row taking a rational value. -/
def InhomogeneousOrderAtMost (u : ℕ → ℚ) (m : ℕ) : Prop :=
  ∃ A : Fin (m+1) → K, (∃ i, A i ≠ 0) ∧ ∃ b : K, ∑ i, A i • jet u i.val = (b : L)

omit hf hu hn in
theorem inhomogeneous_iff (u : ℕ → ℚ) (m : ℕ) :
    InhomogeneousOrderAtMost u m ↔ DependentAt reducedConnection (ground.mkQ (series u)) m := by
  unfold InhomogeneousOrderAtMost DependentAt
  refine exists_congr fun A => and_congr_right fun _ => ?_
  simp_rw [reduced_jet,← map_smul,← map_sum,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change _ ↔ (∑ i, A i • jet u i.val) ∈ (⊥ : IntermediateField K L)
  rw [IntermediateField.mem_bot]
  exact exists_congr fun _ => eq_comm

theorem least_inhomogeneous :
    IsLeast {m | InhomogeneousOrderAtMost (∑ j, U j) m} (∑ i, (f i).order) := by
  have := reduced_finite f hf U hu
  rw [← reduced_rank f hf U hu hn]
  simp_rw [inhomogeneous_iff]
  exact least_order _ _

theorem affine_recovery (i : ι) (n : ℕ) :
    ∃ A : Fin (∑ j, (f j).order) → K, ∃ b : K,
      jet (U i) n = (b : L) + ∑ j, A j • jet (∑ j, U j) j.val := by
  have ht := least_inhomogeneous f hf U hu hn
  simp_rw [inhomogeneous_iff] at ht
  have hm := projection_mem f hf U hu i n
  rw [reducedSpan,order_span _ _ ht,ComplexSeed.initialSpan] at hm
  obtain ⟨A,hA⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  simp_rw [reduced_jet,← map_smul,← map_sum] at hA
  have he : jet (U i) n - ∑ j, A j • jet (∑ j, U j) j.val ∈ ground := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← Submodule.mkQ_apply,map_sub,hA,sub_self]
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp (show _ ∈ (⊥ : IntermediateField K L) from he)
  exact ⟨A,b,sub_eq_iff_eq_add.mp hb.symm⟩

end
end BinomialPowerSums.SeedMixture
