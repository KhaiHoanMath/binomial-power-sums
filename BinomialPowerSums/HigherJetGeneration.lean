import BinomialPowerSums.HigherJetFields
import BinomialPowerSums.SeedJetBounds

/-! # Finite generators for the projective seed fields

The scalar freedom proved in `HigherJetProjective` forces every rational
inhomogeneous relation among the derivatives of a seed to have zero
right hand side. Dividing a common differential equation by the seed
therefore reduces the complete projective field to finitely many
normalized derivatives, uniformly for both families and all exponents.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

attribute [local instance 2000] Ring.toIntAlgebra

/-- A rational linear combination of the seed derivatives cannot equal
a nonzero rational function. This holds at every derivative order. -/
theorem seed_forcing_eq_zero (f : Label) {m : ℕ} (A : Fin (m+1) → K) (b : K)
    (he : ∑ i, (A i : L) * jet (f.companion f.seedIndex) i.val = (b : L)) : b = 0 := by
  let E := allProjectiveSeedJets
  let c := ∑ i, (A i : L) * projectiveSeedJet f i.val
  have hc : c ∈ E := by
    apply E.sum_mem
    intro i _
    exact E.mul_mem (E.algebraMap_mem (A i))
      (IntermediateField.subset_adjoin K _ (Set.mem_range_self (f,i.val)))
  have hm : c * series (f.companion f.seedIndex) = (b : L) := by
    dsimp only [c]
    rw [Finset.sum_mul]
    trans ∑ i : Fin (m+1), (A i : L) * jet (f.companion f.seedIndex) i.val
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, projectiveSeedJet, div_mul_cancel₀ _ (seed_series_ne_zero f)]
    · exact he
  by_cases h0 : c = 0
  · apply (algebraMap K L).injective
    simpa [h0] using hm.symm
  · exfalso
    have hs : series (f.companion f.seedIndex) ∈ E := by
      have hh := E.div_mem (E.algebraMap_mem b) hc
      rw [← hm, mul_div_cancel_left₀ _ h0] at hh
      exact hh
    exact all_seeds_over_all_projective_jets.transcendental f
      (isAlgebraic_algebraMap (A := L) (⟨_,hs⟩ : E))

/-- Normalize an actual seed equation. -/
theorem normalized_seed_equation (f : Label) {m : ℕ} (A : Fin (m+1) → K) (b : K)
    (he : ∑ i, (A i : L) * jet (f.companion f.seedIndex) i.val = (b : L)) :
    ∑ i, (A i : L) * projectiveSeedJet f i.val = 0 := by
  have hb := seed_forcing_eq_zero f A b he
  calc
    ∑ i, (A i : L) * projectiveSeedJet f i.val =
        (∑ i, (A i : L) * jet (f.companion f.seedIndex) i.val) /
          series (f.companion f.seedIndex) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      exact (mul_div_assoc _ _ _).symm
    _ = 0 := by rw [he,hb,map_zero,zero_div]

/-- The order bound is realized by a homogeneous equation for normalized
seed jets of order at least two. -/
theorem exists_normalized_seed_equation (f : Label) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ f.order ∧ ∃ A : Fin (m+1) → K,
      A (Fin.last m) ≠ 0 ∧ ∑ i, (A i : L) * projectiveSeedJet f i.val = 0 := by
  obtain ⟨m,hm,A,hA,b,he⟩ := jet_equation f f.seedIndex
  have hq := normalized_seed_equation f A b he
  refine ⟨m,?_,hm,A,hA,hq⟩
  by_contra hn
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with rfl | rfl
  · have hq' : (A 0 : L) * projectiveSeedJet f 0 = 0 :=
      (Fin.sum_univ_one (fun i : Fin 1 ↦ (A i : L) * projectiveSeedJet f i.val)).symm.trans hq
    rw [projectiveSeedJet_zero,mul_one] at hq'
    apply hA
    apply (algebraMap K L).injective
    simpa only [map_zero,show (Fin.last 0 : Fin 1) = 0 from Fin.ext rfl] using hq'
  · rw [Fin.sum_univ_two] at hq
    simp only [Fin.val_zero, Fin.val_one, projectiveSeedJet_zero, mul_one] at hq
    have ha : (A 1 : L) ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hA
    have hv : projectiveSeedJet f 1 = (algebraMap K L) (-A 0 / A 1) := by
      rw [map_div₀,map_neg]
      apply (eq_div_iff ha).mpr
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_right hq
    have ht : Transcendental K (projectiveSeedJet f 1) := by
      change Transcendental K (jet (f.companion f.seedIndex) 1 / jet (f.companion f.seedIndex) 0)
      rw [← laurentD_jet _ 0]
      exact seed_log_transcendental f
    apply ht
    rw [hv]
    exact isAlgebraic_algebraMap _

private theorem projective_mem_of_equation (f : Label) {m : ℕ} (hm : 2 ≤ m)
    (A : Fin (m+1) → K) (hA : A (Fin.last m) ≠ 0)
    (he : ∑ i, (A i : L) * projectiveSeedJet f i.val = 0) (k : ℕ) :
    projectiveSeedJet f k ∈ field (Set.range fun i : Fin (m-1) ↦ projectiveSeedJet f (i.val+1)) := by
  let E := field (Set.range fun i : Fin (m-1) ↦ projectiveSeedJet f (i.val+1))
  have hl (i : ℕ) (hi : i < m) : projectiveSeedJet f i ∈ E := by
    by_cases h0 : i = 0
    · rw [h0,projectiveSeedJet_zero]
      exact E.one_mem
    · let j : Fin (m-1) := ⟨i-1,by omega⟩
      have heq : j.val + 1 = i := by dsimp [j]; omega
      rw [← heq]
      exact IntermediateField.subset_adjoin K _ (Set.mem_range_self j)
  have htop : projectiveSeedJet f m ∈ E := by
    rw [Fin.sum_univ_castSucc,Fin.val_last] at he
    have hb : (A (Fin.last m) : L) * projectiveSeedJet f m ∈ E := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact E.neg_mem (E.sum_mem fun i _ ↦ E.mul_mem (E.algebraMap_mem _) (hl _ i.isLt))
    have ha : (A (Fin.last m) : L) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr hA
    have hi := E.mul_mem (E.inv_mem (E.algebraMap_mem (A (Fin.last m)))) hb
    simpa only [inv_mul_cancel_left₀ ha] using hi
  have hle (i : ℕ) (hi : i ≤ m) : projectiveSeedJet f i ∈ E := by
    rcases hi.eq_or_lt with rfl | h
    · exact htop
    · exact hl i h
  have hs (x : L) (hx : x ∈ E) : laurentD x ∈ E := by
    refine deriv_adjoin_mem laurentD stable_ratfunc (le_refl E) ?_ hx
    rintro _ ⟨i,rfl⟩
    rw [derivative_projectiveSeedJet]
    exact E.sub_mem (hle _ (by have := i.isLt; omega))
      (E.mul_mem (hl _ (by have := i.isLt; omega)) (hl 1 (by omega)))
  induction k with
  | zero => rw [projectiveSeedJet_zero]; exact E.one_mem
  | succ k ih =>
    rw [← sub_add_cancel (projectiveSeedJet f (k+1))
      (projectiveSeedJet f k * projectiveSeedJet f 1), ← derivative_projectiveSeedJet]
    exact E.add_mem (hs _ ih) (E.mul_mem ih (hl 1 (by omega)))

/-- The normalized derivatives of orders `1,...,order-1` generate all
projective jets of a seed. This is unconditional in the exponent. -/
theorem projectiveSeedJet_mem_initial (f : Label) (k : ℕ) :
    projectiveSeedJet f k ∈
      field (Set.range fun i : Fin (f.order-1) ↦ projectiveSeedJet f (i.val+1)) := by
  obtain ⟨m,hm,ho,A,hA,he⟩ := exists_normalized_seed_equation f
  refine IntermediateField.adjoin.mono _ _ _ ?_ (projective_mem_of_equation f hm A hA he k)
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,by have := i.isLt; omega⟩,rfl⟩

/-- A finite block for every selected label, as elements of the complete
projective seed field. -/
def boundedProjectiveJets (t : Set Label) (a : Σ f : t, Fin (f.val.order-1)) :
    projectiveSeedField t :=
  ⟨projectiveSeedJet a.1.val (a.2.val+1),projectiveSeedJet_mem t a.1 (a.2.val+1)⟩

/-- The bounded normalized blocks generate the entire projective field,
including for infinite selections of labels. -/
theorem boundedProjectiveJets_generate (t : Set Label) :
    IntermediateField.adjoin K (Set.range (boundedProjectiveJets t)) = ⊤ := by
  apply IntermediateField.lift_injective (projectiveSeedField t)
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,-,rfl⟩
    exact a.property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨f,k⟩,rfl⟩
    refine IntermediateField.adjoin.mono _ _ _ ?_ (projectiveSeedJet_mem_initial f.val k)
    rintro _ ⟨i,rfl⟩
    exact ⟨boundedProjectiveJets t ⟨f,i⟩,⟨⟨f,i⟩,rfl⟩,rfl⟩

/-- An explicit finite upper bound on the remaining projective
contribution. The exact higher-exponent dimensions are not asserted. -/
theorem projectiveSeedField_trdeg_le (t : Set Label) [Fintype t] :
    Algebra.trdeg K (projectiveSeedField t) ≤ ↑(∑ f : t, (f.val.order-1)) := by
  have ha : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (boundedProjectiveJets t)))
      (projectiveSeedField t) := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin K (Set.range (boundedProjectiveJets t)) := by
      rw [boundedProjectiveJets_generate]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (A := projectiveSeedField t)
      (⟨x,hx⟩ : IntermediateField.adjoin K (Set.range (boundedProjectiveJets t)))
  have h := (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range (boundedProjectiveJets t))).trans
    Cardinal.mk_range_le
  simpa [Fintype.card_sigma] using h

end
end BinomialPowerSums.LucasRelations
