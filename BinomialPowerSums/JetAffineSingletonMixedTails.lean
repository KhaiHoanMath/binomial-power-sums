import BinomialPowerSums.JetAffineSingletonTails
import BinomialPowerSums.SeedMixtureSeparation

/-!
# Separating shifted observations

The derivative field of a single mixed observation is unchanged
when an arbitrary finite part of its derivative list is removed.
At each order in the remaining tail the pairwise inequivalent
simple modules separate the summands. Each summand is then recovered
from a consecutive block.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ


namespace GermJets

open RationalGermDerivativeFields SeedMixture Module Filter

local notation "G" => Submodule ℚ SequenceGerm

attribute [local instance] tailsBase tailsModule tailsTower
attribute [local instance] FifthComplex.parameter

variable {I : Type} [Fintype I] (f : I → Label) (hf : Function.Injective f)
    (u : I → ℕ → ℚ) (hu : ∀ i, (u i : SequenceGerm) ∈ (f i).solutions)

include hf hu

theorem separate_at (E : IntermediateField K L)
    (hd : ∀ x ∈ E, laurentD x ∈ E) (s : ℕ)
    (h : jet (∑ i, u i) s ∈ E) (i : I) : jet (u i) s ∈ E := by
  let S := E.toSubalgebra.toSubmodule
  have hS : ComplexSeed.ambient.Stable S := hd
  let φ j := evaluate S (f j) (u j)
  let A j := connection (f j)
  let M := ComplexSeed.ambient.quotient S hS
  have hφ (j) : (A j).Horizontal M (φ j) := evaluate_horizontal S hS E.one_mem _ _ (hu j)
  have hz : ∑ j, φ j (vector (f j) s) = 0 := by
    rw [jet_sum] at h
    have he : S.mkQ (∑ j, jet (u j) s) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr h
    rw [map_sum] at he
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
    exact evaluate_all S hS E.one_mem _ _ (hu j) s
  have ht := separate_evaluations A (fun j => simple (f j))
    (fun _ _ h => inequivalent (hf.ne h)) Finset.univ (fun j => vector (f j) s) M φ hφ hz
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (jet (u i) s) = 0
  rw [← evaluate_all S hS E.one_mem _ _ (hu i)]
  exact ht i (Finset.mem_univ i)

theorem mixed_tail (s : ℕ) :
    IntermediateField.adjoin K (range fun k => jet (∑ i, u i) (s + k)) =
      IntermediateField.adjoin K (range (jet (∑ i, u i))) := by
  apply le_antisymm
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨k,rfl⟩
    exact ⟨s+k,rfl⟩
  let E := IntermediateField.adjoin K (range fun k => jet (∑ i, u i) (s + k))
  have h (k : ℕ) : jet (∑ i, u i) (s+k) ∈ E :=
    IntermediateField.subset_adjoin _ _ (mem_range_self k)
  have hd : ∀ x ∈ E, laurentD x ∈ E := by
    intro x hx
    refine deriv_adjoin_mem laurentD stable_ratfunc (le_refl E) ?_ hx
    rintro _ ⟨k,rfl⟩
    rw [laurentD_jet,add_assoc]
    exact h _
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨k,rfl⟩
  rw [jet_sum]
  exact E.sum_mem fun i _ =>
    mem_of_consecutive (f i) (u i) (hu i) E s
      (fun j => separate_at f hf u hu E hd (s+j.val) (h j.val) i) k

end GermJets

end
end BinomialPowerSums.CompanionJets
