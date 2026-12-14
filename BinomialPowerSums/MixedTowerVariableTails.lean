import BinomialPowerSums.MixedTowerVariableIndices

/-! # Repeated blocks in both signs above variable signed base indices

The finite signed base has independent companion-index choices. Every
admissible ordinary exponent at a base index, two ordinary rows at each larger index,
and two signed rows at each index above the signed base coexist. Within
each pair the exponents are distinct; they may recur at different indices.
-/

namespace BinomialPowerSums.Coincident.MixedTowerVariable

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits OddInvariantTower PrescribedMixed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ
local instance tailSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance tailSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ ↦ rfl

private theorem ordinary_mem_below {r j k : ℕ} (hr : 3 ≤ r)
    (hj : j < (r+1)/2) :
    series (ordinaryCompanion r j) ∈ MixedPairs.below k := by
  let a := r-3
  have ha : a+3=r := by dsimp [a]; omega
  have ha' : a+4=r+1 := by omega
  let q : Fin (Label.ordinary a).width := ⟨j,by
    change j < (a+4)/2
    rw [ha']
    exact hj⟩
  have h : series (ordinaryCompanion (a+3) j) ∈ MixedPairs.below k :=
    .inr ⟨_,q,_,companion_row _ _,
      Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),0,rfl⟩
  rwa [ha] at h

private theorem signed_mem_below {r j k : ℕ} (hr : 3 ≤ r)
    (hj : j < r/2) (hjk : j < k) :
    series (alternatingCompanion r j) ∈ MixedPairs.below k := by
  let a := r-3
  have ha : a+3=r := by dsimp [a]; omega
  let q : Fin (Label.alternating a).width := ⟨j,by
    change j < (a+3)/2
    rw [ha]
    exact hj⟩
  have h : series (alternatingCompanion (a+3) j) ∈ MixedPairs.below k :=
    .inr ⟨_,q,_,companion_row _ _,
      Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hjk⟩),0,rfl⟩
  rwa [ha] at h

theorem ordinaryFamily_mem_below (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ)
    (hpq : ∀ i,P i < Q i) (hw : ∀ i,i+b+1 < (P i+4)/2)
    (k : ℕ) (z : OrdinaryIndex) :
    ordinaryFamily b P Q z ∈ MixedPairs.below k := by
  rcases z with (⟨i,q⟩|n)
  · change rationalLift (ordinaryRational b P Q (.inl (i,q))) ∈ _
    rw [ordinary_tail_value]
    have hi := hw i
    have hp := hpq i
    fin_cases q
    · exact ordinary_mem_below (r:=P i+3) (by omega) hi
    · exact ordinary_mem_below (r:=Q i+3) (by omega) (by omega)
  · change rationalLift (ordinaryRational b P Q (.inr n)) ∈ _
    rw [ordinary_base_value]
    exact ordinary_mem_below (by omega) (by omega)

/-- The signed pair tail can be appended to any checked finite signed
base combined with the entire ordinary tower. -/
theorem append_signed_tail {n : ℕ}
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (hw : ∀ i,i+b+1 < (P i+4)/2)
    (e j : Fin n → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hbase : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily b P Q)))
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T : ℕ → ℕ) (hst : ∀ i,S i < T i)
    (hwst : ∀ i,i+k+1 < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (alternatingTail k S T)
        (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily b P Q))) := by
  have hle : field seeds ≤ field (MixedPairs.below (k+1)) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (alternatingTail k S T) :=
    alternating_tail k hk S T hst hwst
  have hm : Set.range
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily b P Q)) ⊆ Set.range (algebraMap E L) := by
    rintro _ ⟨(i|i),rfl⟩
    · have hi : series (alternatingCompanion (e i) (j i)) ∈
          field (MixedPairs.below (k+1)) :=
        IntermediateField.subset_adjoin _ _
          (signed_mem_below (by have := hj i; have := hje i; omega)
            (hje i) (by have := hjk i; omega))
      exact ⟨⟨_,hi⟩,rfl⟩
    · have hi : ordinaryFamily b P Q i ∈ field (MixedPairs.below (k+1)) :=
        IntermediateField.subset_adjoin _ _
          (ordinaryFamily_mem_below b hb P Q hpq hw (k+1) i)
      exact ⟨⟨_,hi⟩,rfl⟩
  exact hbase.sumElim_of_tower (S:=E) hm htail

/-- Both repeated pair tails coexist with at most six distinct signed
base exponents at individually prescribed indices and the entire ordinary
base stage. No cross-index separation of exponents is required. -/
theorem with_signed_tail {n : ℕ} (hn : n ≤ 6)
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (hw : ∀ i,i+b+1 < (P i+4)/2)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T : ℕ → ℕ) (hst : ∀ i,S i < T i)
    (hwst : ∀ i,i+k+1 < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (alternatingTail k S T)
        (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily b P Q))) :=
  append_signed_tail b hb P Q hpq hw e j hj hje
    (at_most_six hn b hb P Q hpq e j he hj hje) k hk hjk S T hst hwst

/-- The cutoff for an arbitrary fixed finite signed base size remains
uniform over both repeated tails and every signed index assignment. -/
theorem uniform_with_signed_tail (n : ℕ) :
    ∃ N : ℕ,∀ b : ℕ,0 < b → ∀ P Q : ℕ → ℕ,(∀ i,P i < Q i) →
      (∀ i,i+b+1 < (P i+4)/2) →
      ∀ e j : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
        (∀ i,0 < j i) → (∀ i,j i < e i/2) →
        ∀ k : ℕ,0 < k → (∀ i,j i ≤ k) →
          ∀ S T : ℕ → ℕ,(∀ i,S i < T i) → (∀ i,i+k+1 < (S i+4)/2) →
            AlgebraicIndependent (field seeds)
              (Sum.elim (alternatingTail k S T)
                (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
                  (ordinaryFamily b P Q))) := by
  obtain ⟨N,hN⟩ := uniform n
  refine ⟨N,?_⟩
  intro b hb P Q hpq hw e j he hE hj hje k hk hjk S T hst hwst
  exact append_signed_tail b hb P Q hpq hw e j hj hje
    (hN b hb P Q hpq e j he hE hj hje) k hk hjk S T hst hwst

/-- Adjoining all seed values to the repeated mixed tower gives joint
independence over the original rational function field. -/
theorem with_signed_tail_and_seeds {n : ℕ} (hn : n ≤ 6)
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (hw : ∀ i,i+b+1 < (P i+4)/2)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T : ℕ → ℕ) (hst : ∀ i,S i < T i)
    (hwst : ∀ i,i+k+1 < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (alternatingTail k S T)
        (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily b P Q)))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (with_signed_tail hn b hb P Q hpq hw e j he hj hje k hk hjk S T hst hwst)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.MixedTowerVariable
