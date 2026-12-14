import BinomialPowerSums.SignedPrescribedSexticAllIndices
import BinomialPowerSums.SignedPrescribedSexticExtension

/-! # A fixed signed sextuple and a uniform tail at individual indices

The fixed six exponents need not be large. One cutoff for the additional
finite family works for every tail and every admissible assignment of
positive companion indices, including different indices in the fixed part.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local instance variableTailSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance variableTailSeedBaseTower :
    IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- A prescribed initial sextuple and any prescribed finite tail above
one cutoff admit arbitrary individual positive companion indices. -/
theorem actual_sextuple_uniform_tail_variable_indices
    (e : Fin 6 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      ∀ j : Fin 6 ⊕ Fin n → ℕ,(∀ i,0 < j i) →
        (∀ i,j i < Sum.elim e t i/2) →
        AlgebraicIndependent (field seeds)
          (fun i ↦ series (alternatingCompanion (Sum.elim e t i) (j i))) := by
  have hge (i : Fin 6) : 4 ≤ e i := hmin.trans (he.monotone (Fin.zero_le i))
  have hm : StrictMono (fun i ↦ e i-1) := by
    intro i k hik
    have h := he hik
    have hi := hge i
    change e i-1 < e k-1
    omega
  obtain ⟨N,hN⟩ := uniform_extension_of_sextuple (fun i ↦ e i-1) hm (by omega) n
  refine ⟨max (N+1) 4,fun t ht hT j hj hje ↦ ?_⟩
  have htmin (i : Fin n) : 4 ≤ t i := (le_max_right _ _).trans (hT i)
  have htm : StrictMono (fun i ↦ t i-1) := by
    intro i k hik
    have h := ht hik
    have hi := htmin i
    change t i-1 < t k-1
    omega
  have hl := hN (fun i ↦ t i-1) htm (fun i ↦ by have := hT i; omega)
  let s : Fin 6 ⊕ Fin n → ℕ := Sum.elim (fun i ↦ e i-1) (fun i ↦ t i-1)
  have hs (i : Fin 6 ⊕ Fin n) : 2 ≤ s i := by
    cases i with
    | inl i => dsimp [s]; have := hge i; omega
    | inr i => dsimp [s]; have := htmin i; omega
  have heq (i : Fin 6 ⊕ Fin n) : s i+1=Sum.elim e t i := by
    cases i with
    | inl i => dsimp [s]; have := hge i; omega
    | inr i => dsimp [s]; have := htmin i; omega
  have hb : AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (halfReduced (s i))) :=
    OddDigitLaw.independent_of_linearIndependent _ (fun i ↦ half_reduced_law (s i)) hl
  have h := variable_companions_of_reduced s j hs hj
    (fun i ↦ by simpa only [heq] using hje i) hb
  convert h using 1
  funext i
  simp only [HalfBlocks.row,rationalLift_apply,lift_mk,heq]

/-- All seed values may also be retained, with the same cutoff
independent of both the tail and the companion-index assignment. -/
theorem actual_sextuple_uniform_tail_variable_indices_with_seeds
    (e : Fin 6 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      ∀ j : Fin 6 ⊕ Fin n → ℕ,(∀ i,0 < j i) →
        (∀ i,j i < Sum.elim e t i/2) →
        AlgebraicIndependent (RatFunc ℂ)
          (Sum.elim (fun i ↦ series (alternatingCompanion (Sum.elim e t i) (j i)))
            (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨N,hN⟩ := actual_sextuple_uniform_tail_variable_indices e he hmin n
  refine ⟨N,fun t ht hT j hj hje ↦ ?_⟩
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (hN t ht hT j hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.SignedPrescribed
