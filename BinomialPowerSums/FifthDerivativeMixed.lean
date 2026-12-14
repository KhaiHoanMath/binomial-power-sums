import BinomialPowerSums.FifthDerivativeTranscendenceBasis
import BinomialPowerSums.SeedJetExtensions
import BinomialPowerSums.LastCompanions

/-!
# A shifted fifth-power quartet with other seeds and relative companions

At every starting order, four consecutive derivatives of the fifth-power
seed remain algebraically independent jointly with one arbitrarily chosen
derivative of every other ordinary or alternating seed. Every family
independent over the field of all seed derivatives can be adjoined to this
family. In particular all last positive companions can be retained.

The starting order is universally quantified; one quartet is selected at a
time. No simultaneous independence of all fifth-power derivatives is claimed.
-/

namespace BinomialPowerSums.FifthComplex

open CompanionJets PrimeJet LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local instance derivativeMixedSeedAlgebra : Algebra K (PrimeJet.field PrimeJet.seeds) :=
  (PrimeJet.field PrimeJet.seeds).toSubalgebra.algebra
local instance derivativeMixedSeedTower :
    IsScalarTower K (PrimeJet.field PrimeJet.seeds) L :=
  .of_algebraMap_eq (R := K) (S := PrimeJet.field PrimeJet.seeds) (A := L) fun _ => rfl

/-- Every shifted fifth-power quartet is jointly independent with one
arbitrary derivative of every other seed of both signs. -/
theorem four_consecutive_with_all_other_jets (k : ℕ) (d : Label → ℕ) :
    AlgebraicIndependent K
      (Sum.elim (fun i : Fin 4 => complexJet (k+i.val))
        (fun f : ↥(({Label.ordinary 2} : Set Label)ᶜ) =>
          jet (f.val.companion f.val.seedIndex) (d f.val))) := by
  apply seed_field_family_with_remaining_jets {Label.ordinary 2} _
    (four_consecutive_algebraicIndependent k) _ d
  intro i
  rw [complexJet_eq_seedJet]
  exact seed_jet_mem {Label.ordinary 2}
    ⟨Label.ordinary 2,Set.mem_singleton (Label.ordinary 2)⟩ (k+i.val)

private theorem derivative_mixed_seed_mem (f : Label) (n : ℕ) :
    jet (f.companion f.seedIndex) n ∈ PrimeJet.field PrimeJet.seeds :=
  IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,n,rfl⟩

/-- Relative companion independence can be retained jointly with a
shifted fifth-power quartet and one derivative of every other seed. -/
theorem relative_family_with_four_consecutive_derivatives {ι : Type}
    (u : ι → L) (hu : AlgebraicIndependent (PrimeJet.field PrimeJet.seeds) u)
    (k : ℕ) (d : Label → ℕ) :
    AlgebraicIndependent K
      (Sum.elim u (Sum.elim (fun i : Fin 4 => complexJet (k+i.val))
        (fun f : ↥(({Label.ordinary 2} : Set Label)ᶜ) =>
          jet (f.val.companion f.val.seedIndex) (d f.val)))) := by
  have h := four_consecutive_with_all_other_jets k d
  apply h.sumElim_of_tower (S := PrimeJet.field PrimeJet.seeds) _ hu
  rintro _ ⟨i|f,rfl⟩
  · have hm : complexJet (k+i.val) ∈ PrimeJet.field PrimeJet.seeds := by
      rw [complexJet_eq_seedJet]
      exact derivative_mixed_seed_mem (.ordinary 2) (k+i.val)
    exact ⟨(⟨_,hm⟩ : PrimeJet.field PrimeJet.seeds),rfl⟩
  · exact ⟨(⟨_,derivative_mixed_seed_mem f.val (d f.val)⟩ :
      PrimeJet.field PrimeJet.seeds),rfl⟩

end
end BinomialPowerSums.FifthComplex

namespace BinomialPowerSums.Coincident.LastCompanions

open CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Every last positive companion in both signs, a shifted quartet of
fifth-power derivatives, and one arbitrary derivative of every other seed
are jointly algebraically independent over `ℂ(z)`. -/
theorem with_fifth_quartet_and_all_other_jets (k : ℕ) (d : Label → ℕ) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim values (Sum.elim (fun i : Fin 4 => FifthComplex.complexJet (k+i.val))
        (fun f : ↥(({Label.ordinary 2} : Set Label)ᶜ) =>
          jet (f.val.companion f.val.seedIndex) (d f.val)))) :=
  FifthComplex.relative_family_with_four_consecutive_derivatives values independent k d

end
end BinomialPowerSums.Coincident.LastCompanions
