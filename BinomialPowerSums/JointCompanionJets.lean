import BinomialPowerSums.LastCompanions
import BinomialPowerSums.SeedJetExtensions

/-!
# A fifth-power derivative pair together with relative companion families

Any family independent over the field of all seed derivatives can be
retained jointly with two distinct fifth-power derivatives and one
arbitrary derivative of every other seed. In particular this applies
to the actual last positive companion at every exponent of both signs.
-/

namespace BinomialPowerSums.FifthComplex

open CompanionJets PrimeJet LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local instance seedBaseAlgebra : Algebra K (PrimeJet.field PrimeJet.seeds) :=
  (PrimeJet.field PrimeJet.seeds).toSubalgebra.algebra
local instance seedBaseTower : IsScalarTower K (PrimeJet.field PrimeJet.seeds) L :=
  .of_algebraMap_eq (R := K) (S := PrimeJet.field PrimeJet.seeds) (A := L) fun _ => rfl

private theorem seed_derivative_mem (f : Label) (n : ℕ) :
    jet (f.companion f.seedIndex) n ∈ PrimeJet.field PrimeJet.seeds :=
  IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,n,rfl⟩

/-- Relative companion independence can be combined with the actual
fifth-power derivative pair and arbitrary derivatives of all other seeds. -/
theorem relative_family_with_distinct_derivative_pair {ι : Type}
    (u : ι → L) (hu : AlgebraicIndependent (PrimeJet.field PrimeJet.seeds) u)
    {k l : ℕ} (hkl : k ≠ l) (d : Label → ℕ) :
    AlgebraicIndependent K
      (Sum.elim u (Sum.elim ![complexJet k,complexJet l]
        (fun f : ↥(({Label.ordinary 2} : Set Label)ᶜ) =>
          jet (f.val.companion f.val.seedIndex) (d f.val)))) := by
  have h := distinct_derivative_pair_with_all_other_jets hkl d
  apply h.sumElim_of_tower (S := PrimeJet.field PrimeJet.seeds) _ hu
  rintro _ ⟨i|f,rfl⟩
  · have hm : (![complexJet k,complexJet l] i) ∈ PrimeJet.field PrimeJet.seeds := by
      fin_cases i
      · change complexJet k ∈ PrimeJet.field PrimeJet.seeds
        rw [complexJet_eq_seedJet]
        exact seed_derivative_mem (.ordinary 2) k
      · change complexJet l ∈ PrimeJet.field PrimeJet.seeds
        rw [complexJet_eq_seedJet]
        exact seed_derivative_mem (.ordinary 2) l
    exact ⟨(⟨_,hm⟩ : PrimeJet.field PrimeJet.seeds),rfl⟩
  · exact ⟨(⟨_,seed_derivative_mem f.val (d f.val)⟩ : PrimeJet.field PrimeJet.seeds),rfl⟩

end
end BinomialPowerSums.FifthComplex

namespace BinomialPowerSums.Coincident.LastCompanions

open CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Every last positive companion in both families, two distinct
fifth-power derivatives, and one arbitrary derivative of every other seed
form one algebraically independent family over ℂ(z). -/
theorem with_fifth_pair_and_all_other_jets {k l : ℕ} (hkl : k ≠ l) (d : Label → ℕ) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim values (Sum.elim ![FifthComplex.complexJet k,FifthComplex.complexJet l]
        (fun f : ↥(({Label.ordinary 2} : Set Label)ᶜ) =>
          jet (f.val.companion f.val.seedIndex) (d f.val)))) :=
  FifthComplex.relative_family_with_distinct_derivative_pair values independent hkl d

end
end BinomialPowerSums.Coincident.LastCompanions
