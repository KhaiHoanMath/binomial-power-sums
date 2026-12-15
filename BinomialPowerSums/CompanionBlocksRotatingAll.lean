import BinomialPowerSums.CompanionBlocksRotatingMixed
import BinomialPowerSums.CompanionBlocksSignedPairs

/-!
# Mixed towers with changing ordinary and signed pairs

The initial signed family may be any six admissible exponents, or
infinitely many batches separated at their boundaries. Above a common
bound for its indices, independently chosen pairs are admitted at each
subsequent signed level.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Mixed

open PowerSeries PrimeJet SharedPrime CompanionJets HarmonicDigits
open SignedHarmonicDigits SignedExtension SignedPrescribed
open Companions (alternatingCompanion)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "L" => LaurentSeries ℂ
local instance rotatingSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance rotatingSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ => rfl

variable {σ : Type*} {ι : Type}
variable (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r d : σ → ℕ) (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i) (hc : Compatible P Q r d)

include hP hPQ hr in
theorem append_pairs {τ : Type*}
    (e j : τ → ℕ)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hbase : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)))
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d))) := by
  have hle : field seeds ≤ field (SignedPairs.base (k+1)) :=
    IntermediateField.adjoin.mono _ _ _ (fun _ h => .inl (.inl h))
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (HalfBlocks.towerRows S T J) :=
    SignedPairs.tower k hk S T J hst hJ hinjJ hw
  have hmem (i) : ordinaryFamily P Q r d i ∈ SignedPairs.base (k+1) := by
    rw [ordinaryFamily_eq P Q hP hPQ r d hr]
    apply Or.inr
    rcases i with ⟨n,b⟩ | i
    · cases b
      · exact ⟨Q n-1,n+1,rfl⟩
      · exact ⟨P n-1,n+1,rfl⟩
    · exact ⟨r i-1,d i,rfl⟩
  apply hbase.sumElim_of_tower (S:=E) _ htail
  rintro _ ⟨(i|i),rfl⟩
  · have hi : series (alternatingCompanion (e i) (j i)) ∈
        field (SignedPairs.base (k+1)) :=
      IntermediateField.subset_adjoin _ _
        (SignedPairs.signed_mem (by have := hj i; have := hje i; omega)
          (hje i) (by have := hjk i; omega))
    exact ⟨⟨_,hi⟩,rfl⟩
  · have hi : ordinaryFamily P Q r d i ∈ field (SignedPairs.base (k+1)) :=
      IntermediateField.subset_adjoin _ _ (hmem i)
    exact ⟨⟨_,hi⟩,rfl⟩

include hP hPQ hr hinj hne hd hc

/-- Up to six distinct signed exponents at independently prescribed
positive admissible indices coexist with the full varying ordinary family.
The ordinary and signed exponent sets need not be disjoint. -/
theorem at_most_six {n : ℕ} (hn : n ≤ 6)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hj i; have := hje i; omega
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hmin i
    have hk := hmin k
    change e i-1=e k-1 at hik
    omega
  exact actual_joint_of_reduced P Q hP hPQ r d hr hinj hne hd hc e j
    (fun i ↦ by have := hmin i; omega) hj hje
    (reduced_at_most_six hn (fun i ↦ e i-1) hei (fun i ↦ by have := hmin i; omega))

/-- Up to six distinct signed base exponents with individual admissible
indices, followed by arbitrary admissible signed pairs. -/
theorem with_pairs {n : ℕ} (hn : n ≤ 6)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d))) :=
  append_pairs P Q hP hPQ r d hr e j hj hje
    (at_most_six P Q hP hPQ r d hr hinj hne hd hc hn e j he hj hje)
    k hk hjk S T J hst hJ hinjJ hw

theorem batches_with_pairs
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d))) :=
  append_pairs P Q hP hPQ r d hr e j hj hje
    (batches P Q hP hPQ r d hr hinj hne hd hc b e j hb hfirst he hgap hj hje)
    k hk hjk S T J hst hJ hinjJ hw

/-- Joint independence over the original rational function field with
every signed and ordinary seed, plus the tower of later signed pairs. -/
theorem batches_with_pairs_and_all_seeds
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (batches_with_pairs P Q hP hPQ r d hr hinj hne hd hc b e j hb hfirst he hgap
      hj hje k hk hjk S T J hst hJ hinjJ hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Mixed
