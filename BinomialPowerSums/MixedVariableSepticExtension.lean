import BinomialPowerSums.MixedVariableFamilies
import BinomialPowerSums.SignedPrescribedSepticVariableExtension

/-! # Seven prescribed signed exponents, uniform tails, and both signs

The initial signed septuple may contain any increasing exponents starting
at four. For each tail cardinality, a single cutoff works for all
prescribed increasing tails, every family of distinct ordinary exponents,
and every admissible individual companion-index assignment on both signs.
The cutoff depends only on the fixed septuple and the tail cardinality.
-/

namespace BinomialPowerSums.Coincident.MixedVariable
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open SignedPrescribed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

local instance septicTailSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance septicTailSeedBaseTower :
    IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

universe u

/-- Retain seven prescribed signed exponents and any ordinary family.
One tail cutoff works for all individual positive companion indices on
both signs and for every increasing tail of the requested cardinality. -/
theorem actual_septuple_uniform_tail
    (e : Fin 7 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0) (n : ℕ) :
    ∃ N : ℕ,∀ {κ : Type u} (r j : κ → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r → (∀ i,0 < j i) →
      ∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      ∀ k : Fin 7 ⊕ Fin n → ℕ,(∀ i,0 < k i) →
        (∀ i,k i < Sum.elim e t i/2) →
        AlgebraicIndependent (field seeds)
          (Sum.elim
            (fun i ↦ series (alternatingCompanion (Sum.elim e t i) (k i)))
            (fun a ↦ series (ordinaryCompanion (r a) (j a)))) := by
  have hge (i : Fin 7) : 4 ≤ e i := hmin.trans (he.monotone (Fin.zero_le i))
  have hm : StrictMono (fun i ↦ e i-1) := by
    intro i a hia
    have h := he hia
    have hi := hge i
    change e i-1 < e a-1
    omega
  obtain ⟨N,hN⟩ := uniform_extension_of_septuple (fun i ↦ e i-1) hm (by omega) n
  refine ⟨max (N+1) 4,fun {κ} r j hr hinj hj t ht hT k hk hke ↦ ?_⟩
  have htmin (i : Fin n) : 4 ≤ t i := (le_max_right _ _).trans (hT i)
  have htm : StrictMono (fun i ↦ t i-1) := by
    intro i a hia
    have h := ht hia
    have hi := htmin i
    change t i-1 < t a-1
    omega
  have hl := hN (fun i ↦ t i-1) htm (fun i ↦ by have := hT i; omega)
  let E : Fin 7 ⊕ Fin n → ℕ := Sum.elim e t
  have hl' : LinearIndependent ℚ (fun i ↦ halfReduced (E i-1)) := by
    convert hl using 1
    funext i
    cases i <;> rfl
  let q : (Fin 7 ⊕ Fin n) ≃ Fin (7+n) := finSumFinEquiv
  have h := actual_of_reduced_independence r j hr hinj hj
    (fun i ↦ E (q.symm i)) (fun i ↦ k (q.symm i))
    (fun i ↦ hk (q.symm i)) (fun i ↦ hke (q.symm i))
    (hl'.comp q.symm q.symm.injective)
  have hq : Function.Injective (Sum.map q (id : κ → κ)) :=
    Sum.map_injective.mpr ⟨q.injective,Function.injective_id⟩
  convert h.comp (Sum.map q id) hq using 1
  funext z
  cases z with
  | inl i =>
    simp only [Function.comp_apply,Sum.map_inl,Sum.elim_inl,Equiv.symm_apply_apply,E]
  | inr a => rfl

/-- The same cutoff retains all ordinary and alternating seed values
over the original rational function field. -/
theorem actual_septuple_uniform_tail_with_seeds
    (e : Fin 7 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0) (n : ℕ) :
    ∃ N : ℕ,∀ {κ : Type u} (r j : κ → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r → (∀ i,0 < j i) →
      ∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      ∀ k : Fin 7 ⊕ Fin n → ℕ,(∀ i,0 < k i) →
        (∀ i,k i < Sum.elim e t i/2) →
        AlgebraicIndependent (RatFunc ℂ)
          (Sum.elim
            (Sum.elim
              (fun i ↦ series (alternatingCompanion (Sum.elim e t i) (k i)))
              (fun a ↦ series (ordinaryCompanion (r a) (j a))))
            (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨N,hN⟩ := actual_septuple_uniform_tail.{u} e he hmin n
  refine ⟨N,fun {κ} r j hr hinj hj t ht hT k hk hke ↦ ?_⟩
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (hN r j hr hinj hj t ht hT k hk hke)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.MixedVariable
