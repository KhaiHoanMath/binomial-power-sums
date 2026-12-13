import BinomialPowerSums.HalfCombined

/-! # Highest alternating rows of even exponent in the simultaneous basis

The highest index j at exponent 2(j+1) first becomes available at this
exponent. Every earlier alternating row in the pairing enumeration must
therefore have smaller index. Ordinary predecessors have smaller scale.
This works on arbitrary subsets of labels, including the full family.
-/

namespace BinomialPowerSums.CompanionJets

open PrimeJet
open scoped LaurentSeries RatFunc
noncomputable section

private theorem earlier_stage {s j : ℕ} (he : s+3 = 2*(j+1))
    {a : Label} {k : ℕ} (hw : k < a.width)
    (hlt : Nat.pair (labelNumber a) k < Nat.pair (2*s+1) j) :
    stage a k < stage (.alternating s) j := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  cases a with
  | ordinary m => exact .inl (by decide : 1 < 2)
  | alternating m =>
    refine .inr ⟨rfl, ?_⟩
    change k < j
    change k < (m+3)/2 at hw
    change Nat.pair (2*m+1) k < _ at hlt
    by_contra! h
    have hm : 2*s+1 ≤ 2*m+1 := by omega
    have hl : StrictMono (fun n ↦ Nat.pair n j) := fun _ _ ↦ Nat.pair_lt_pair_left _
    have hr : StrictMono (Nat.pair (2*m+1)) := fun _ _ ↦ Nat.pair_lt_pair_right _
    exact hlt.not_ge ((hl.monotone hm).trans (hr.monotone h))

variable {t : Set Label} (i : CompanionIndex t) {s : ℕ}
    (hf : i.1.val = .alternating s) (he : s+3 = 2*(i.2.val+1))
include hf he

/-- Every predecessor has strictly smaller prime-denominator stage. -/
theorem even_alternating_top_predecessor (k : CompanionIndex t)
    (hk : enumeration k < enumeration i) :
    stage k.1.val k.2.val < stage i.1.val i.2.val := by
  rw [congrArg (fun a ↦ stage a i.2.val) hf]
  apply earlier_stage he k.2.isLt
  have hnum : labelNumber i.1.val = 2*s+1 := congrArg labelNumber hf
  simpa only [enumeration, hnum] using hk

/-- The highest alternating row at every even exponent at least four
occurs in the simultaneous transcendence basis. -/
theorem even_alternating_top_positive : 0 < relativeDepth enumeration i := by
  have h := PrimeJet.increment_positive enumeration i (by omega)
    (fun k hk ↦ .inr (even_alternating_top_predecessor i hf he k hk))
  dsimp only at h
  rw [relativeDepth_increments enumeration i] at h
  exact_mod_cast h

/-- From exponent six onward the highest alternating row contributes
both its value and its first derivative in the simultaneous basis. -/
theorem even_alternating_top_ge_two (hi : 2 ≤ i.2.val) :
    2 ≤ relativeDepth enumeration i :=
  alternating_depth_ge_two_of_pairs first_alternating_pair later_alternating_pairs
    enumeration i hf (by omega)
    (fun k hk ↦ .inr ⟨hi, even_alternating_top_predecessor i hf he k hk⟩)

end
end BinomialPowerSums.CompanionJets
