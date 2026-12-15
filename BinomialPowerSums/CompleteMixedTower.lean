import BinomialPowerSums.CompleteMixedExtension
import BinomialPowerSums.OrdinaryCompleteSeven

/-!
# Alternating pairs above any independent ordinary block

Any independent ordinary family over the seed field can be enlarged
by two arbitrary positive positions at each signed exponent. If these
indices are bounded by `d`, any higher indices may also be used with
two freely varying exponents at each level.
-/

namespace BinomialPowerSums.CompleteMixed

open Coincident CompanionBlocks HarmonicDigits Companions PrimeJet SharedPrime CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ
variable {σ τ : Type*} {ι : Type}

theorem tower (r j : σ → ℕ) (s k : τ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hj : ∀ i,0 < j i)
    (hk : ∀ i,0 < k i) (hw : ∀ i,k i < s i/2)
    (hi : ∀ i t,s i = s t → k i = k t → i=t)
    (ha : ∀ i t v, s t = s i → s v = s i → t ≠ i → v ≠ i → t = v)
    (h : AlgebraicIndependent E (fun i ↦ series (ordinaryCompanion (r i) (j i))))
    (d : ℕ) (hd : 0 < d) (hk' : ∀ i, k i ≤ d)
    (S T J : ι → ℕ) (hst : ∀ i, S i < T i)
    (hJ : ∀ i, d < J i) (hji : Function.Injective J) (hw' : ∀ i, J i < (S i+4)/2) :
    AlgebraicIndependent E (Sum.elim (HalfBlocks.towerRows S T J) (entries r j s k)) := by
  have low := append_pairs r j s k hr hj hk hw hi ha h
  have hle : E ≤ field (SignedPairs.base (d+1)) :=
    IntermediateField.adjoin.mono _ _ _ (fun _ h ↦ .inl (.inl h))
  let K := IntermediateField.extendScalars hle
  have high : AlgebraicIndependent K (HalfBlocks.towerRows S T J) :=
    SignedPairs.tower d hd S T J hst hJ hji hw'
  refine low.sumElim_of_tower (S:=K) ?_ high
  rintro _ ⟨z,rfl⟩
  rcases z with i|i
  · have hm : series (ordinaryCompanion (r i) (j i)) ∈ field (SignedPairs.base (d+1)) := by
      apply IntermediateField.subset_adjoin
      refine .inr ⟨r i-1,j i,?_⟩
      rw [U,rationalLift_apply,lift_mk,Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)]
    exact ⟨⟨_,hm⟩,rfl⟩
  · have hm : series (alternatingCompanion (s i) (k i)) ∈ field (SignedPairs.base (d+1)) :=
      IntermediateField.subset_adjoin _ _ (SignedPairs.signed_mem
        (by have := hk i; have := hw i; omega) (hw i) (Nat.lt_succ_of_le (hk' i)))
    exact ⟨⟨_,hm⟩,rfl⟩

/-- The first two positive positions at every signed exponent where
they exist. Their first coordinates count from exponent three. -/
abbrev Low := {z : ℕ × ℕ // 0 < z.2 ∧ z.2 ≤ 2 ∧ z.2 < (z.1+3)/2}

theorem low_pair (i t v : Low) (h1 : t.val.1+3 = i.val.1+3)
    (h2 : v.val.1+3 = i.val.1+3) (ht : t ≠ i) (hv : v ≠ i) : t = v := by
  have h3 : t.val.2 ≠ i.val.2 := fun h ↦ ht (Subtype.ext (Prod.ext (Nat.add_right_cancel h1) h))
  have h4 : v.val.2 ≠ i.val.2 := fun h ↦ hv (Subtype.ext (Prod.ext (Nat.add_right_cancel h2) h))
  have := i.property
  have := t.property
  have := v.property
  exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem all_low (r j : σ → ℕ) (hr : ∀ i,3 ≤ r i) (hj : ∀ i,0 < j i)
    (h : AlgebraicIndependent E (fun i ↦ series (ordinaryCompanion (r i) (j i))))
    (S T J : ι → ℕ) (hst : ∀ i, S i < T i)
    (hJ : ∀ i, 3 ≤ J i) (hji : Function.Injective J) (hw' : ∀ i, J i < (S i+4)/2) :
    AlgebraicIndependent E (Sum.elim (HalfBlocks.towerRows S T J)
      (entries r j (fun z : Low ↦ z.val.1+3) (fun z ↦ z.val.2))) :=
  tower r j _ _ hr hj (fun i ↦ i.property.1) (fun i ↦ i.property.2.2)
    (fun _ _ h h' ↦ Subtype.ext (Prod.ext (Nat.add_right_cancel h) h'))
    low_pair h 2 (by decide) (fun i ↦ i.property.2.1) S T J hst hJ hji hw'

end
end BinomialPowerSums.CompleteMixed
