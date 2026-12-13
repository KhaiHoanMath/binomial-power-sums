import BinomialPowerSums.SharedPrimeTower

/-!
# Appending alternating companions to the two-exponent tower

All derivatives of all ordinary companions are integral throughout a
fixed neighbourhood of the alternating half-prime window once the prime
is sufficiently large. Consequently one can append alternating rows of
distinct positive indices to any independent family of ordinary jets.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open Filter Companions CompanionJets
open scoped PowerSeries LaurentSeries RatFunc

noncomputable section

/-- All ordinary jets, including those beyond the basis in the manuscript. -/
def ordinaryJets : Set (LaurentSeries ℂ) :=
  {y | ∃ s i d, jet (ordinaryCompanion (s+1) i) d = y}

theorem ordinaryJets_supported (a k : ℕ) :
    ∀ y ∈ ordinaryJets, Supported (front (.alternating a)) (2*(k-1)) y := by
  rintro _ ⟨s,i,d,rfl⟩
  refine ⟨_, ?_, lift_derivatives (ordinaryCompanion (s+1) i) d⟩
  exact (ordinary_profile s i d).mem (.inr (by
    rw [stage, stage, Prod.Lex.toLex_lt_toLex]
    exact .inl (by change 1 < 2; decide)))

variable {ι : Type*} (A : ι → ℕ) (J : ∀ i, Fin (Label.alternating (A i)).width)
  (V : ι → ℕ → ℚ)

/-- Distinct positive alternating rows over the field of all ordinary jets.
The rows may include arbitrary finite-prefix modifications. -/
theorem alternating_over_ordinary
    (hV : ∀ i, Row (.alternating (A i)) (J i) (V i))
    (hpos : ∀ i, 0 < (J i).val) (hdist : Function.Injective (fun i ↦ (J i).val)) :
    AlgebraicIndependent (field (seeds ∪ ordinaryJets)) (fun i ↦ series (V i)) := by
  classical
  let x (i : ι) := series (V i)
  have hfin (t : Finset ι) :
      AlgebraicIndepOn (field (seeds ∪ ordinaryJets)) x (t : Set ι) := by
    induction t using Finset.induction_on_max_value (fun i ↦ (J i).val) with
    | empty =>
      rw [Finset.coe_empty]
      exact algebraicIndependent_empty_type_iff.mpr (algebraMap (field (seeds ∪ ordinaryJets)) (LaurentSeries ℂ)).injective
    | insert a t ha hmax ht =>
      rw [Finset.coe_insert]
      apply ht.insert
      apply over_adjoin
      unfold x
      rw [← lift_mk]
      apply ((hV a).jump (hpos a)).over_field (tendsto_front _)
      rintro y ((hy | hy) | ⟨b,hb,rfl⟩)
      · exact seeds_supported _ _ _ hy
      · exact ordinaryJets_supported _ _ _ hy
      · have hlt : (J b).val < (J a).val :=
          (hmax b hb).lt_of_ne fun h ↦ ha (hdist h ▸ hb)
        exact (hV b).supported (.inr (by
          rw [stage, stage, Prod.Lex.toLex_lt_toLex]
          exact .inr ⟨rfl, hlt⟩)) 0
  refine algebraicIndependent_of_finite_type fun t ht ↦ ?_
  simpa only [Set.Finite.coe_toFinset] using hfin ht.toFinset

private theorem attach {K L : Type*} [Field K] [Field L] [Algebra K L]
    {α β : Type*} {x : α → L} {y : β → L} (E : IntermediateField K L)
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent E y)
    (hm : ∀ i, x i ∈ E) : AlgebraicIndependent K (Sum.elim y x) := by
  apply hx.sumElim_of_tower (S := E) _ hy
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨x i,hm i⟩,rfl⟩

/-- Append a family of distinct-index alternating rows to any independent
collection of ordinary jets. -/
theorem append_alternating {κ : Type*} {x : κ → LaurentSeries ℂ}
    (hx : AlgebraicIndependent (field seeds) x) (hm : ∀ i, x i ∈ ordinaryJets)
    (hV : ∀ i, Row (.alternating (A i)) (J i) (V i))
    (hpos : ∀ i, 0 < (J i).val) (hdist : Function.Injective (fun i ↦ (J i).val)) :
    AlgebraicIndependent (field seeds) (Sum.elim (fun i ↦ series (V i)) x) := by
  let E : IntermediateField (field seeds) (LaurentSeries ℂ) :=
    IntermediateField.extendScalars (show field seeds ≤ field (seeds ∪ ordinaryJets) from
      IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
  apply attach E hx (alternating_over_ordinary A J V hV hpos hdist)
  intro i
  change _ ∈ field (seeds ∪ ordinaryJets)
  exact IntermediateField.subset_adjoin _ _ (Set.mem_union_right seeds (hm i))

/-- Two ordinary exponents at every positive index together with an
arbitrary family of alternating rows at distinct positive indices. -/
theorem paired_and_alternating (S T : ℕ → ℕ)
    (hs : ∀ i, 2 ≤ S i) (hst : ∀ i, S i < T i)
    (hV : ∀ i, Row (.alternating (A i)) (J i) (V i))
    (hpos : ∀ i, 0 < (J i).val) (hdist : Function.Injective (fun i ↦ (J i).val)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (V i)) (paired S T)) := by
  apply append_alternating A J V (paired_independent S T hs hst) _ hV hpos hdist
  rintro ⟨i,k⟩
  fin_cases k
  · exact ⟨S i,i+1,0,rfl⟩
  · exact ⟨T i,i+1,0,rfl⟩

/-- In the original indexing, any two fixed ordinary exponents `s+1,t+1`
may be combined with alternating companions of different positive indices.
Alternating label `a` denotes exponent `a+3`. -/
theorem two_ordinary_and_alternating {s t : ℕ} (hs : 2 ≤ s) (hst : s < t)
    (hpos : ∀ i, 0 < (J i).val) (hdist : Function.Injective (fun i ↦ (J i).val)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (A i + 3) (J i).val))
        (paired (fun _ ↦ s) (fun _ ↦ t))) :=
  paired_and_alternating A J _ _ _ (fun _ ↦ hs) (fun _ ↦ hst)
    (fun i ↦ companion_row _ (J i)) hpos hdist

end

end BinomialPowerSums.PrimeJet.SharedPrime
