import BinomialPowerSums.SeedMixtureRank
import BinomialPowerSums.SeedMixtureTower

/-!
# Exact initial derivative blocks for arbitrary observed mixtures

In the quotient by the rational functions take as many derivatives of
each observation as the increase in the weighted projection rank. They
form a linear basis. Hence these initial jets generate the complete
derivative field, with no requirement that the observed sums or their
projections be independent. This proves rational generation by the
linear blocks, which may be longer than the algebraic blocks of §12.
-/

namespace BinomialPowerSums.SeedMixture

open CompanionJets RationalGermDerivativeFields
open scoped RatFunc LaurentSeries Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

variable {ι κ : Type*}

private theorem rows_eq (W : ι → ℕ → ℚ) (s : Set ι) :
    LinearTower.rows reducedConnection (fun i => ground.mkQ (series (W i))) s =
      jetSpan (fun i : s => W i.val) := by
  apply le_antisymm
  · exact LinearTower.rows_le _ _ (fun i hi => cyclic_le_jetSpan (fun a : s => W a.val) ⟨i,hi⟩)
  · apply jetSpan_le.mpr
    intro i n
    rw [← reduced_jet]
    exact LinearTower.le_rows reducedConnection (fun j => ground.mkQ (series (W j))) i.prop
      (Submodule.subset_span ⟨n,rfl⟩)

private theorem rows_univ (W : ι → ℕ → ℚ) :
    LinearTower.rows reducedConnection (fun i => ground.mkQ (series (W i))) Set.univ =
      jetSpan W := by
  rw [rows_eq]
  exact le_antisymm (jetSpan_le.mpr (fun i n => mem_jetSpan W i.val n))
    (jetSpan_le.mpr (fun i n => mem_jetSpan (fun a : (Set.univ : Set ι) => W a.val)
      ⟨i,Set.mem_univ _⟩ n))

variable [Fintype κ] (f : κ → Label) (hf : Function.Injective f) (U : κ → ι → ℕ → ℚ)
  (hu : ∀ j i, (U j i : SequenceGerm) ∈ (f j).solutions)

/-- The rank computed on a subfamily of observations. -/
def prefixRank (s : Set ι) := weightedRank f (fun j (i : s) => U j i.val)

/-- Number of linear coordinates needed for the next observation. -/
def stepLength (ord : ι → ℕ) (i : ι) :=
  prefixRank f U {j | ord j ≤ ord i} - prefixRank f U {j | ord j < ord i}

def initialJets (ord : ι → ℕ) (p : Σ i, Fin (stepLength f U ord i)) : L :=
  jet (observed U p.1) p.2.val

variable [Fintype ι]

include hf hu in
private theorem ranks (s : Set ι) :
    let S := LinearTower.rows reducedConnection
      (fun i => ground.mkQ (series (observed U i))) s
    Module.Finite K S ∧ reducedConnection.Stable S ∧ Module.finrank K S = prefixRank f U s := by
  dsimp only
  rw [rows_eq]
  have h := observed_rank f hf (fun j (i : s) => U j i.val) (fun j i => hu j i.val)
  exact ⟨h.1,jetSpan_stable _,h.2⟩

variable (ord : ι → ℕ) (hi : Function.Injective ord)
include hf hu hi

theorem initial_blocks :
    LinearIndependent K (ground.mkQ ∘ initialJets f U ord) ∧
    Submodule.span K (Set.range (ground.mkQ ∘ initialJets f U ord)) =
      jetSpan (observed U) ∧
    (∑ i, stepLength f U ord i) = weightedRank f U := by
  let D := reducedConnection
  let x i := ground.mkQ (series (observed U i))
  let r := prefixRank f U
  have hp := ranks f hf U hu
  have hfin (s) : Module.Finite K (LinearTower.rows D x s) := (hp s).1
  have hs (s) : D.Stable (LinearTower.rows D x s) := (hp s).2.1
  have hr (s) : Module.finrank K (LinearTower.rows D x s) = r s := (hp s).2.2
  have he : ground.mkQ ∘ initialJets f U ord =
      LinearTower.initial D x (LinearTower.length r ord) := by
    funext p
    exact (reduced_jet _ _).symm
  rw [he]
  refine ⟨LinearTower.independent D x r ord hfin hs hr hi,?_,?_⟩
  · exact (LinearTower.spans D x r ord hfin hs hr hi).trans (rows_univ (observed U))
  · have h := LinearTower.sum_lengths D x r ord hfin hr hi
    have heq : r Set.univ = weightedRank f U := by
      rw [← hr,show LinearTower.rows D x Set.univ = _ from rows_univ (observed U)]
      exact (observed_rank f hf U hu).2
    exact h.trans heq

/-- Every derivative of every constituent can be recovered by an affine
linear expression in just the selected derivatives of the observed sums. -/
theorem recover_projections (j : κ) (i : ι) (n : ℕ) :
    ∃ a : (Σ i, Fin (stepLength f U ord i)) → K, ∃ b : K,
      jet (U j i) n = (b : L) + ∑ p, a p • initialJets f U ord p := by
  have hm : ground.mkQ (jet (U j i) n) ∈ jetSpan (observed U) := by
    rw [jetSpan_observed f hf U hu]
    exact le_iSup (fun k => jetSpan (U k)) j (mem_jetSpan (U j) i n)
  rw [← (initial_blocks f hf U hu ord hi).2.1] at hm
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  have he : jet (U j i) n - ∑ p, a p • initialJets f U ord p ∈ ground := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← Submodule.mkQ_apply,map_sub,map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr ha.symm
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp (show _ ∈ (⊥ : IntermediateField K L) from he)
  exact ⟨a,b,sub_eq_iff_eq_add.mp hb.symm⟩

/-- The initial derivatives generate the full derivative field. -/
theorem initial_generators :
    IntermediateField.adjoin K (Set.range (initialJets f U ord)) = field (observed U) := by
  let E := IntermediateField.adjoin K (Set.range (initialJets f U ord))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨(p.1,p.2.val),rfl⟩
  · unfold observed
    rw [field_eq_iSup f hf U hu]
    apply iSup_le
    intro j
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    change jet (U j i) n ∈ E
    obtain ⟨a,b,hb⟩ := recover_projections f hf U hu ord hi j i n
    rw [hb]
    exact E.add_mem (E.algebraMap_mem _) (E.sum_mem (fun p _ =>
      E.toSubalgebra.smul_mem (IntermediateField.subset_adjoin K _ (Set.mem_range_self p)) _))

end
end BinomialPowerSums.SeedMixture
