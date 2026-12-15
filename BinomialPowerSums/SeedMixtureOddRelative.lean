import BinomialPowerSums.SeedMixtureOddPairs
import BinomialPowerSums.SeedMixturePairs

/-!
# Two independent jets over an outer differential field

The projective obstruction and the independent scaling of each seed
together give a lower bound of two on a relative field increment. The
field of coefficients here includes every derivative of each outer
seed, with no restriction on the derivative orders.
-/

namespace BinomialPowerSums.SeedMixture

open PrimeJet CompanionJets LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- The one additional projective direction needed for a relative
two-jet lower bound can be taken to be the logarithmic derivative. -/
theorem pair_of_relative_log (t : Set Label) (f : Label)
    (ht : Transcendental (seedDifferentialField t) (projectiveSeedJet f 1)) :
    AlgebraicIndependent (seedDifferentialField t)
      (fun i : Fin 2 => jet (f.companion f.seedIndex) i.val) := by
  let U := seedDifferentialField t
  have hft : f ∉ t := by
    intro hf
    have h : projectiveSeedJet f 1 ∈ U :=
      U.div_mem (seed_jet_mem t ⟨f,hf⟩ 1) (seed_jet_mem t ⟨f,hf⟩ 0)
    exact ht (isAlgebraic_algebraMap (A := L) (⟨_,h⟩ : U))
  let v (g : Label) := series (g.companion g.seedIndex)
  let E := IntermediateField.adjoin allProjectiveSeedJets (v '' t)
  have hv : AlgebraicIndependent allProjectiveSeedJets v := all_seeds_over_all_projective_jets
  have hi : Transcendental E (v f) :=
    IntermediateField.transcendental_adjoin_iff.mpr (hv.transcendental_adjoin hft)
  have hq (g : Label) (n : ℕ) : projectiveSeedJet g n ∈ E :=
    E.algebraMap_mem (⟨projectiveSeedJet g n,
      IntermediateField.subset_adjoin K _ (Set.mem_range_self (g,n))⟩ : allProjectiveSeedJets)
  have hu : ∀ y ∈ U, y ∈ E := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨g,n⟩,rfl⟩ := hy
      have h : v g.val ∈ E := IntermediateField.subset_adjoin _ _ ⟨g.val,g.prop,rfl⟩
      have hh := E.mul_mem (hq g.val n) h
      simpa only [v,projectiveSeedJet,div_mul_cancel₀ _ (seed_series_ne_zero g.val)] using hh
    | algebraMap a =>
      exact E.algebraMap_mem (⟨_,allProjectiveSeedJets.algebraMap_mem a⟩ : allProjectiveSeedJets)
    | add x y _ _ hx hy => exact E.add_mem hx hy
    | mul x y _ _ hx hy => exact E.mul_mem hx hy
    | inv x _ hx => exact E.inv_mem hx
  apply pair_independent _ (1:U) (projectiveSeedJet f 1) ht
  · rw [map_one,one_mul]
    rfl
  · apply PrimeJet.transfer hi
    intro b
    have hm : ∀ y ∈ IntermediateField.adjoin U {projectiveSeedJet f 1}, y ∈ E := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy =>
        rw [Set.mem_singleton_iff.mp hy]
        exact hq f 1
      | algebraMap a => exact hu _ a.prop
      | add x y _ _ hx hy => exact E.add_mem hx hy
      | mul x y _ _ hx hy => exact E.mul_mem hx hy
      | inv x _ hx => exact E.inv_mem hx
    exact isAlgebraic_algebraMap (A := L) (⟨_,hm _ b.prop⟩ : E)

namespace OddSeeds

/-- For r = 2m+3 ≥ 5, the base may contain every derivative of
all lower ordinary seeds and of the alternating cubic. -/
theorem relative_pair (m : ℕ) (hm : 0 < m) :
    AlgebraicIndependent (seedDifferentialField (outer (2*m+3)))
      (fun i : Fin 2 => jet (Companions.ordinaryCompanion (2*m+3) 0) i.val) :=
  pair_of_relative_log _ (.ordinary (2*m)) (log_transcendental m hm)

/-- The whole infinite family of pairs remains independent together
with one arbitrary derivative of each remaining ordinary and
alternating seed. -/
theorem pairs_with_remaining_jets (d : Label → ℕ) :
    AlgebraicIndependent K
      (Sum.elim (fun p : ℕ × Fin 2 =>
        jet ((labels p.1).companion (labels p.1).seedIndex) p.2.val)
        (fun f : ↥((Set.range labels)ᶜ) =>
          jet (f.val.companion f.val.seedIndex) (d f.val))) := by
  apply seed_field_family_with_remaining_jets _ _ simultaneous_pairs _ d
  exact fun p => seed_jet_mem _ ⟨labels p.1,Set.mem_range_self p.1⟩ p.2.val

end OddSeeds

end
end BinomialPowerSums.SeedMixture
