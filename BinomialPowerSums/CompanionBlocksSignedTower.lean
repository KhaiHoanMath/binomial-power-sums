import BinomialPowerSums.CompanionBlocksMixed
import BinomialPowerSums.CompanionBlocksSignedPairs

/-!
# Signed pair towers over two complete ordinary blocks

An arbitrary admissible signed pair is allowed at each distinct
index above the signed base. In particular two chosen signed exponents
may recur throughout their common admissible range. Neither an ordinary
index cutoff nor disjointness of the two exponent sets is required.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Mixed

open PowerSeries PrimeJet SharedPrime CompanionJets HarmonicDigits
open Companions (alternatingCompanion)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "L" => LaurentSeries ℂ
local instance tailSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance tailSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ => rfl

variable {σ : Type*} {ι : Type}

theorem append_pairs {n : ℕ}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (e j : Fin n → ℕ)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hbase : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)))
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d))) := by
  have hle : field seeds ≤ field (SignedPairs.base (k+1)) :=
    IntermediateField.adjoin.mono _ _ _ (fun _ h => .inl (.inl h))
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (HalfBlocks.towerRows S T J) :=
    SignedPairs.tower k hk S T J hst hJ hinjJ hw
  have hmem (i) : ordinaryFamily p q r d i ∈ SignedPairs.base (k+1) := by
    rw [ordinaryFamily_eq p q hp hpq r d hr]
    apply Or.inr
    rcases i with ⟨n,b⟩ | i
    · cases b
      · exact ⟨q-1,n+1,rfl⟩
      · exact ⟨p-1,n+1,rfl⟩
    · exact ⟨r i-1,d i,rfl⟩
  apply hbase.sumElim_of_tower (S:=E) _ htail
  rintro _ ⟨(i|i),rfl⟩
  · have hi : series (alternatingCompanion (e i) (j i)) ∈
        field (SignedPairs.base (k+1)) :=
      IntermediateField.subset_adjoin _ _
        (SignedPairs.signed_mem (by have := hj i; have := hje i; omega)
          (hje i) (by have := hjk i; omega))
    exact ⟨⟨_,hi⟩,rfl⟩
  · have hi : ordinaryFamily p q r d i ∈ field (SignedPairs.base (k+1)) :=
      IntermediateField.subset_adjoin _ _ (hmem i)
    exact ⟨⟨_,hi⟩,rfl⟩

/-- Up to six distinct signed base exponents with individual admissible
indices, followed by arbitrary admissible signed pairs. -/
theorem with_pairs {n : ℕ} (hn : n ≤ 6)
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d))) :=
  append_pairs p q hp hpq r d hr e j hj hje
    (at_most_six hn p q hp hpq r d hr hinj hne hd e j he hj hje)
    k hk hjk S T J hst hJ hinjJ hw

/-- For every finite signed base size there is a single signed cutoff
independent of the ordinary blocks, the individual indices and the
entire subsequent signed tower. -/
theorem uniform_with_pairs (n : ℕ) :
    ∃ N : ℕ, ∀ p q : ℕ,3 ≤ p → p < q →
      ∀ r d : σ → ℕ,(∀ i,3 ≤ r i) → Function.Injective r →
      (∀ i,r i ≠ p ∧ r i ≠ q) → (∀ i,0 < d i) →
      ∀ e j : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
        (∀ i,0 < j i) → (∀ i,j i < e i/2) →
        ∀ k : ℕ,0 < k → (∀ i,j i ≤ k) →
          ∀ S T J : ι → ℕ,(∀ i,S i < T i) → (∀ i,k < J i) →
            Function.Injective J → (∀ i,J i < (S i+4)/2) →
              AlgebraicIndependent (field seeds)
                (Sum.elim (HalfBlocks.towerRows S T J)
                  (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
                    (ordinaryFamily p q r d))) := by
  obtain ⟨N,hN⟩ := uniform (σ:=σ) n
  refine ⟨N,?_⟩
  intro p q hp hpq r d hr hinj hne hd e j he hE hj hje k hk hjk S T J hst hJ hinjJ hw
  exact append_pairs p q hp hpq r d hr e j hj hje
    (hN p q hp hpq r d hr hinj hne hd e j he hE hj hje)
    k hk hjk S T J hst hJ hinjJ hw

/-- The entire mixed tower jointly with all labelled seed values. -/
theorem with_pairs_and_all_seeds {n : ℕ} (hn : n ≤ 6)
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (with_pairs hn p q hp hpq r d hr hinj hne hd e j he hj hje k hk hjk
      S T J hst hJ hinjJ hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Mixed
