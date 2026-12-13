import BinomialPowerSums.FifthDerivativePairs

/-!
# Higher derivative pairs together with every other seed

An independent family in the differential field of a chosen set of seeds
can be retained together with one arbitrarily selected derivative from
every other seed. In particular, every pair of distinct derivatives of
the actual fifth-power seed is independent jointly with one derivative
of every other ordinary and alternating seed. This does not claim a
full four-jet basis for the fifth-power seed.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local instance seedFieldAlgebra (t : Set Label) : Algebra K (seedDifferentialField t) :=
  (seedDifferentialField t).toSubalgebra.algebra
local instance seedFieldTower (t : Set Label) : IsScalarTower K (seedDifferentialField t) L :=
  .of_algebraMap_eq (R := K) (S := seedDifferentialField t) (A := L) fun _ => rfl

/-- Retain an independent family in one seed differential field while
adjoining an arbitrary derivative from every disjoint seed label. -/
theorem seed_field_family_with_remaining_jets {ι : Type} (t : Set Label)
    (x : ι → L) (hx : AlgebraicIndependent K x)
    (hm : ∀ i, x i ∈ seedDifferentialField t) (d : Label → ℕ) :
    AlgebraicIndependent K
      (Sum.elim x (fun f : ↥(tᶜ) => jet (f.val.companion f.val.seedIndex) (d f.val))) := by
  have hy := selected_seed_jets_over_disjoint_derivatives t tᶜ disjoint_compl_right d
  have hr : Set.range x ⊆ Set.range (algebraMap (seedDifferentialField t) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(⟨x i,hm i⟩ : seedDifferentialField t),rfl⟩
  have h := hx.sumElim_of_tower (S := seedDifferentialField t) hr hy
  convert h.comp (Equiv.sumComm ι ↥(tᶜ)) (Equiv.sumComm ι ↥(tᶜ)).injective using 1
  funext z
  cases z <;> rfl

/-- Every independent derivative pair remains independent jointly with
one derivative of every other label, with no bound on those orders. -/
theorem seed_pair_with_remaining_jets (f : Label) (k l : ℕ)
    (hpair : AlgebraicIndependent K
      ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l])
    (d : Label → ℕ) :
    AlgebraicIndependent K
      (Sum.elim ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l]
        (fun g : ↥(({f} : Set Label)ᶜ) => jet (g.val.companion g.val.seedIndex) (d g.val))) := by
  apply seed_field_family_with_remaining_jets {f} _ hpair _ d
  intro i
  fin_cases i
  · exact seed_jet_mem {f} ⟨f,Set.mem_singleton f⟩ k
  · exact seed_jet_mem {f} ⟨f,Set.mem_singleton f⟩ l

/-- The arithmetic lower bound gives a simultaneous derivative-pair
theorem for either seed family, with all other labels retained. -/
theorem seed_pair_below_arithmetic_bound_with_remaining (f : Label) {k l : ℕ}
    (hkl : k < l) (hl : l < 2*(f.width-1)) (d : Label → ℕ) :
    AlgebraicIndependent K
      (Sum.elim ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l]
        (fun g : ↥(({f} : Set Label)ᶜ) => jet (g.val.companion g.val.seedIndex) (d g.val))) :=
  seed_pair_with_remaining_jets f k l (seed_jet_pair_below_arithmetic_bound f hkl hl) d

end
end BinomialPowerSums.LucasRelations

namespace BinomialPowerSums.FifthComplex

open CompanionJets LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Every two distinct fifth-power derivatives, jointly with one
arbitrary derivative from every other seed of both signs. -/
theorem distinct_derivative_pair_with_all_other_jets {k l : ℕ} (hkl : k ≠ l)
    (d : Label → ℕ) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim ![complexJet k,complexJet l]
        (fun f : ↥(({Label.ordinary 2} : Set Label)ᶜ) =>
          jet (f.val.companion f.val.seedIndex) (d f.val))) := by
  have hp : AlgebraicIndependent (RatFunc ℂ)
      ![jet ((Label.ordinary 2).companion (Label.ordinary 2).seedIndex) k,
        jet ((Label.ordinary 2).companion (Label.ordinary 2).seedIndex) l] := by
    simpa only [← complexJet_eq_seedJet] using distinct_derivative_pairs_independent hkl
  simpa only [← complexJet_eq_seedJet] using
    seed_pair_with_remaining_jets (.ordinary 2) k l hp d

end
end BinomialPowerSums.FifthComplex
