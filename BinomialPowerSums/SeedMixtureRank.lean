import BinomialPowerSums.SeedMixtureSpan

/-!
# Exact linear derivative rank of arbitrary mixtures

The projected germ ranks may be zero and a projected family may be
dependent. Choosing rational bases within the projected spaces gives
the exact formula ∑ d_f rank(U_f) for the dimension of the observed
derivative span modulo ℂ(z).
-/

namespace BinomialPowerSums.SeedMixture

open CompanionJets RationalGermDerivativeFields MixedCompanionGermFields
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

local notation "K" => RatFunc ℂ

variable {ι κ : Type*} (f : κ → Label) (hf : Function.Injective f)

include hf in
private theorem sigma_independent {J : κ → Type*} (W : ∀ j, J j → ℕ → ℚ)
    (hi : ∀ j, LinearIndependent ℚ (fun i => (W j i : SequenceGerm))) :
    IndependentGerms (fun p : Σ j, J j => f p.1) (fun p => W p.1 p.2) := by
  intro g
  let I := {p : Σ j, J j // f p.1 = g}
  by_cases h : Nonempty I
  · obtain ⟨⟨⟨k,a⟩,hk⟩⟩ := h
    let e (p : I) : J k := cast (congrArg J (hf (p.prop.trans hk.symm))) p.val.2
    have he (p : I) : (⟨k,e p⟩ : Σ j, J j) = p.val := by
      rcases p with ⟨⟨l,b⟩,hl⟩
      have hlk : l = k := hf (hl.trans hk.symm)
      subst l
      rfl
    have hinj : Function.Injective e := by
      intro p q hp
      apply Subtype.ext
      rw [← he p,← he q,hp]
    convert (hi k).comp e hinj using 1
    funext p
    exact congrArg (fun a : Σ j, J j => (W a.1 a.2 : SequenceGerm)) (he p).symm
  · have : IsEmpty I := not_nonempty_iff.mp h
    exact linearIndependent_empty_type

/-- The projected rational germ ranks weighted by the corresponding
seed differential orders. -/
def weightedRank [Fintype κ] (U : κ → ι → ℕ → ℚ) : ℕ :=
  ∑ j, germRank (U j) * (f j).order

include hf in
theorem observed_rank [Fintype κ] [Fintype ι] (U : κ → ι → ℕ → ℚ)
    (hu : ∀ j i, (U j i : SequenceGerm) ∈ (f j).solutions) :
    Module.Finite K (jetSpan (observed U)) ∧
      Module.finrank K (jetSpan (observed U)) = weightedRank f U := by
  choose W hi hs using fun j => exists_independent_spanning_family (U j)
  let I := Σ j, Fin (germRank (U j))
  let g (p : I) := f p.1
  let A (p : I) := W p.1 p.2
  have hA (p : I) : (A p : SequenceGerm) ∈ (g p).solutions := by
    have hle : germSpan (U p.1) ≤ (g p).solutions := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hu _ i
    apply hle
    rw [← hs]
    exact Submodule.subset_span (Set.mem_range_self p.2)
  have he : jetSpan (observed U) = jetSpan A := by
    rw [jetSpan_observed f hf U hu,show jetSpan A = _ from jetSpan_sigma W]
    exact iSup_congr fun j => jetSpan_eq_of_germSpan_eq _ _ (hs j).symm
  rw [he]
  obtain ⟨hfin,hr⟩ := independent_rank g A hA (sigma_independent f hf W hi)
  refine ⟨hfin,hr.trans ?_⟩
  unfold g
  dsimp only [I]
  rw [Fintype.sum_sigma]
  simp [weightedRank]

end
end BinomialPowerSums.SeedMixture
