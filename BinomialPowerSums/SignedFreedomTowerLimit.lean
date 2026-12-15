import BinomialPowerSums.SignedFreedomTowerPrefix

/-!
# Passing from finite stages to an arbitrary family

A polynomial relation uses finitely many coordinates. Take the
largest index occurring in the relation to find a stage where each
of those coordinates has reached its final value.
-/

namespace BinomialPowerSums.SignedFreedom.Tower

open PowerSeries PrimeJet CompanionJets Coincident HarmonicDigits SignedHarmonicDigits
open SignedPrescribed WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

theorem limit_of_prefixes {K A : Type*} [Field K] [Field A] [Algebra K A]
    (j : ι → ℕ) (k : κ → ℕ) (x : ι → A) (y : κ → A) (v : ν → A)
    (u : ℕ → ι → A) (hstage : ∀ n i, j i ≤ n → u n i = x i)
    (hpre : ∀ n, 0 < n → AlgebraicIndependent K
      (Sum.elim (u n) (Sum.elim (fun i : Below k n => y i.val) v))) :
    AlgebraicIndependent K (Sum.elim x (Sum.elim y v)) := by
    classical
    apply algebraicIndependent_of_finite_type
    intro t ht
    let level : ι ⊕ (κ ⊕ ν) → ℕ := Sum.elim j (Sum.elim k (fun _ => 0))
    let N := ht.toFinset.sup level + 1
    have hle (z) (hz : z ∈ t) : level z ≤ N :=
      (Finset.le_sup (f:=level) (ht.mem_toFinset.mpr hz)).trans (Nat.le_succ _)
    have h := hpre N (Nat.succ_pos _)
    let e : t → ι ⊕ (Below k N ⊕ ν)
      | ⟨Sum.inl i,_⟩ => Sum.inl i
      | ⟨Sum.inr (Sum.inl i),hi⟩ => Sum.inr (Sum.inl ⟨i,hle _ hi⟩)
      | ⟨Sum.inr (Sum.inr i),_⟩ => Sum.inr (Sum.inr i)
    let q : ι ⊕ (Below k N ⊕ ν) → ι ⊕ (κ ⊕ ν) := Sum.map id (Sum.map Subtype.val id)
    have he : Function.Injective e := by
      have hq (z : t) : q (e z)=z.val := by rcases z with ⟨i|(i|i),_⟩ <;> rfl
      intro x y hxy
      apply Subtype.ext
      rw [← hq,← hq,hxy]
    convert h.comp e he using 1
    funext z
    rcases z with ⟨i|(i|i),hz⟩
    · exact hstage N i (hle _ hz) |>.symm
    · rfl
    · rfl

end
end BinomialPowerSums.SignedFreedom.Tower
