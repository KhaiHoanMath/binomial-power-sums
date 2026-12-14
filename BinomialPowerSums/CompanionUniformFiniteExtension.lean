import BinomialPowerSums.AlgebraicUniformFamilies
import BinomialPowerSums.OrdinaryVariableAllIndices
import BinomialPowerSums.SignedPrescribedAllIndices

/-! # Uniform companion tuples after arbitrary finite adjunction

Any prescribed finite set of Laurent series may be adjoined to the field
of all seed derivatives. For every finite tuple size, all sufficiently
large distinct exponents still give independent companions, uniformly
over their individual admissible positive indices. The cutoff may depend
on the adjoined set and tuple size, but not on the selected exponents or
indices. The result uses one companion per exponent.
-/

namespace BinomialPowerSums.CompanionUniformFiniteExtension
open PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "L" => LaurentSeries ℂ

private theorem ordinary_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ e : Fin n → ℕ,
      Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ, (∀ i,0 < j i) →
        AlgebraicIndependent (field seeds)
          (fun i ↦ series (ordinaryCompanion (e i) (j i))) :=
  ⟨5,fun e he hlarge j hj ↦
    Coincident.OrdinaryVariable.variable_positive_indices e j hlarge he hj⟩

private theorem alternating_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ e : Fin n → ℕ,
      Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ, (∀ i,0 < j i ∧ j i < e i/2) →
        AlgebraicIndependent (field seeds)
          (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
  obtain ⟨N,hN⟩ := Coincident.SignedPrescribed.uniform_actual_variable_indices n
  exact ⟨N,fun e he hlarge j hj ↦
    hN e he hlarge j (fun i ↦ (hj i).1) (fun i ↦ (hj i).2)⟩

/-- Arbitrary finitely many Laurent series can be adjoined before taking
uniformly independent ordinary companion tuples. -/
theorem ordinary_over_finite_field (S : Set L) (hS : S.Finite) (n : ℕ) :
    ∃ N : ℕ, ∀ e : Fin n → ℕ,
      Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ, (∀ i,0 < j i) →
        AlgebraicIndependent (IntermediateField.adjoin (field seeds) S)
          (fun i ↦ series (ordinaryCompanion (e i) (j i))) :=
  AlgebraicSelection.uniform_families_over_finite_field
    (fun r j ↦ series (ordinaryCompanion r j)) (fun _ j ↦ 0 < j)
    ordinary_uniform S hS n

/-- The signed cutoff is uniform over all individual admissible indices. -/
theorem alternating_over_finite_field (S : Set L) (hS : S.Finite) (n : ℕ) :
    ∃ N : ℕ, ∀ e : Fin n → ℕ,
      Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ, (∀ i,0 < j i) → (∀ i,j i < e i/2) →
        AlgebraicIndependent (IntermediateField.adjoin (field seeds) S)
          (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
  obtain ⟨N,hN⟩ := AlgebraicSelection.uniform_families_over_finite_field
    (fun r j ↦ series (alternatingCompanion r j))
    (fun r j ↦ 0 < j ∧ j < r/2) alternating_uniform S hS n
  exact ⟨N,fun e he hlarge j hj hje ↦ hN e he hlarge j (fun i ↦ ⟨hj i,hje i⟩)⟩

/-- A fixed finite independent family may already mix signs, indices,
and derivative orders. Every sufficiently large ordinary tuple extends it. -/
theorem ordinary_with_finite_independent {ι : Type*} [Finite ι]
    (g : ι → L) (hg : AlgebraicIndependent (field seeds) g) (n : ℕ) :
    ∃ N : ℕ, ∀ e : Fin n → ℕ,
      Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ, (∀ i,0 < j i) →
        AlgebraicIndependent (field seeds)
          (Sum.elim (fun i ↦ series (ordinaryCompanion (e i) (j i))) g) :=
  AlgebraicSelection.uniform_families_with_finite_independent
    (fun r j ↦ series (ordinaryCompanion r j)) (fun _ j ↦ 0 < j)
    ordinary_uniform g hg n

/-- Every sufficiently large admissible signed tuple extends the same
finite independent family, uniformly in its positive indices. -/
theorem alternating_with_finite_independent {ι : Type*} [Finite ι]
    (g : ι → L) (hg : AlgebraicIndependent (field seeds) g) (n : ℕ) :
    ∃ N : ℕ, ∀ e : Fin n → ℕ,
      Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ, (∀ i,0 < j i) → (∀ i,j i < e i/2) →
        AlgebraicIndependent (field seeds)
          (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i))) g) := by
  obtain ⟨N,hN⟩ := AlgebraicSelection.uniform_families_with_finite_independent
    (fun r j ↦ series (alternatingCompanion r j))
    (fun r j ↦ 0 < j ∧ j < r/2) alternating_uniform g hg n
  exact ⟨N,fun e he hlarge j hj hje ↦ hN e he hlarge j (fun i ↦ ⟨hj i,hje i⟩)⟩

end
end BinomialPowerSums.CompanionUniformFiniteExtension
