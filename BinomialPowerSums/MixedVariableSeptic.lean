import BinomialPowerSums.MixedVariableFamilies
import BinomialPowerSums.SignedPrescribedSeptic

/-! # Seven prescribed signed exponents with arbitrary ordinary indices

The seventh coefficient certificate supplies the only additional
arithmetic input needed by the mixed variable-index recovery theorem.
-/

namespace BinomialPowerSums.Coincident.MixedVariable
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open SignedPrescribed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- At most seven arbitrary signed exponents coexist with any distinct
ordinary family. Every positive companion index on both signs is individual. -/
theorem actual_at_most_seven {κ : Type*} {n : ℕ} (hn : n ≤ 7)
    (r j : κ → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i)
    (e : Fin n → ℕ) (he : Function.Injective e)
    (k : Fin n → ℕ) (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
        (fun a ↦ series (ordinaryCompanion (r a) (j a)))) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hk i; have := hke i; omega
  have hi : Function.Injective (fun i ↦ e i-1) := by
    intro i a h
    apply he
    have h₁ := hmin i
    have h₂ := hmin a
    omega
  exact actual_of_reduced_independence r j hr hinj hj e k hk hke
    (reduced_at_most_seven hn (fun i ↦ e i-1) hi (fun i ↦ by have := hmin i; omega))

/-- Retain all seed values together with the seven-exponent mixed family. -/
theorem actual_at_most_seven_with_seeds {κ : Type*} {n : ℕ} (hn : n ≤ 7)
    (r j : κ → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i)
    (e : Fin n → ℕ) (he : Function.Injective e)
    (k : Fin n → ℕ) (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim
        (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
          (fun a ↦ series (ordinaryCompanion (r a) (j a))))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (actual_at_most_seven hn r j hr hinj hj e he k hk hke)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.MixedVariable
