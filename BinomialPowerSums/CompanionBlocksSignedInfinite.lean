import BinomialPowerSums.CompanionBlocksSignedTower
import BinomialPowerSums.CompanionBlocksSignedBatches

/-!
# Infinitely many prescribed signed companions with two full ordinary blocks

Use finite character to retain the entire ordinary system as each finite
initial segment of the signed family is recovered. The result allows
infinitely many finite batches of arbitrary lengths, with no gap
restriction within a batch, and a separate positive admissible index
at each exponent. Above any common bound for these indices one may also
include an independent tower of signed pairs.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Mixed

open PowerSeries PrimeJet SharedPrime CompanionJets HarmonicDigits
open SignedHarmonicDigits SignedExtension
open Companions (alternatingCompanion)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "L" => LaurentSeries ℂ
local instance batchesSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance batchesSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ => rfl

variable {σ τ : Type*} {ι : Type}

/-- No finiteness restriction on either sign. -/
theorem arbitrary_of_reduced
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : τ → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i => halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set τ := Sum.inl ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inl_injective.injOn
  let := ht.fintype
  let n := Fintype.card t
  let E : t ≃ Fin n := Fintype.equivFin _
  let a : Fin n → τ := Subtype.val ∘ E.symm
  have ha : Function.Injective a := Subtype.val_injective.comp E.symm.injective
  have h := actual_joint_of_reduced p q hp hpq r d hr hinj hne hd (e ∘ a) (j ∘ a)
    (fun i => by have := hj (a i); have := hje (a i); dsimp; omega)
    (fun i => hj (a i)) (fun i => hje (a i)) (hlin.comp a ha)
  let f : s → Fin n ⊕ ((ℕ × Bool) ⊕ σ) := fun z => match z with
    | ⟨Sum.inl i,hi⟩ => Sum.inl (E ⟨i,hi⟩)
    | ⟨Sum.inr i,_⟩ => Sum.inr i
  have hf : Function.Injective f := by
    have hdecode (x : s) : Sum.map a id (f x)=x.val := by
      rcases x with ⟨i|i,hi⟩
      · simp [a,f]
      · rfl
    intro x y hxy
    apply Subtype.ext
    rw [← hdecode x,← hdecode y,hxy]
  convert h.comp f hf using 1
  funext z
  rcases z with ⟨i|i,hi⟩
  · simp [a,f]
  · rfl

/-- Arbitrary consecutive batches after an initial block of up to six
terms. The separation thresholds depend only on the signed exponents
and the block lengths. -/
theorem batches
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)) :=
  arbitrary_of_reduced p q hp hpq r d hr hinj hne hd e j hj hje
    (SignedExtension.independent b e hb hfirst he
      (fun i => by have := hj i; have := hje i; omega) hgap)

theorem batches_with_pairs
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d))) :=
  append_pairs p q hp hpq r d hr e j hj hje
    (batches p q hp hpq r d hr hinj hne hd b e j hb hfirst he hgap hj hje)
    k hk hjk S T J hst hJ hinjJ hw

/-- Joint independence over the original rational function field with
every signed and ordinary seed, plus the tower of later signed pairs. -/
theorem batches_with_pairs_and_all_seeds
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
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
    (batches_with_pairs p q hp hpq r d hr hinj hne hd b e j hb hfirst he hgap
      hj hje k hk hjk S T J hst hJ hinjJ hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Mixed
