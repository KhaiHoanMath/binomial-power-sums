import BinomialPowerSums.FifthCompanionShiftedJets
import BinomialPowerSums.MixedPairs

/-!
# The full fifth-power derivative basis with mixed companion towers

All twelve fifth-power derivative coordinates can be retained alongside
two independently prescribed ordinary companions at every index at least
three, one alternating companion at index one, and two independently
prescribed alternating companions at every index at least two. The
exponents may vary with the index, subject only to admissibility and
distinctness within each pair.

The fifth-power quartet starts may be chosen separately for the three
companions. This strengthens the mixed independence theorem to the entire
fifth-power companion differential field. The additional rows here are
companion values; no complete higher-exponent derivative block is asserted.
-/

namespace BinomialPowerSums.FifthCompanionMixed

open CompanionJets PrimeJet PrimeJet.SharedPrime Companions MixedPairs
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- The twelve canonical fifth-power jets with independent quartet starts. -/
def coordinates (k : Fin 3 → ℕ) (p : Fin 3 × Fin 4) : L :=
  jet (ordinaryCompanion 5 p.1.val) (k p.1+p.2.val)

private theorem coordinates_lower (k : Fin 3 → ℕ) (p : Fin 3 × Fin 4) :
    coordinates k p ∈ seeds ∪ lower 3 :=
  .inr ⟨4,p.1.val,k p.1+p.2.val,p.1.isLt,rfl⟩

private theorem coordinates_before_signed (k : Fin 3 → ℕ) (p : Fin 3 × Fin 4) :
    coordinates k p ∈ below 1 := by
  let j : Fin (Label.ordinary 2).width := p.1
  exact .inr ⟨_,j,_,companion_row _ _,
    Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),k p.1+p.2.val,rfl⟩

/-- Full fifth-power derivative coordinates and an infinite mixed
family of prescribed positive companions are jointly independent. -/
theorem twelve_jets_with_mixed_towers (k : Fin 3 → ℕ) (a : ℕ)
    (P Q S T : ℕ → ℕ) (hpq : ∀ i, P i < Q i)
    (hu : ∀ i, i+3 < (P i+4)/2)
    (hst : ∀ i, S i < T i) (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent K (combined (coordinates k) 2 a P Q S T) :=
  combine 2 a P Q S T hpq hu hst hw
    (FifthCompanionShifted.twelve_canonical_shifted_independent k)
    (coordinates_lower k) (coordinates_before_signed k)

/-- The external companion-value index set: the signed tail, its first
row, and the ordinary tail. -/
abbrev TowerIndex := (ℕ × Fin 2) ⊕ (Unit ⊕ (ℕ × Fin 2))

/-- The companion values adjoined to the complete fifth-power field. -/
def towerValues (a : ℕ) (P Q S T : ℕ → ℕ) : TowerIndex → L :=
  Sum.elim (alternatingTail S T)
    (Sum.elim (fun _ : Unit => series (alternatingCompanion (a+4) 1))
      (ordinaryTail 2 P Q))

private def reassociate {ι : Type} : TowerIndex ⊕ ι →
    (ℕ × Fin 2) ⊕ (Unit ⊕ ((ℕ × Fin 2) ⊕ ι))
  | .inl (.inl p) => .inl p
  | .inl (.inr (.inl p)) => .inr (.inl p)
  | .inl (.inr (.inr p)) => .inr (.inr (.inl p))
  | .inr p => .inr (.inr (.inr p))

private theorem reassociate_injective {ι : Type} :
    Function.Injective (reassociate (ι := ι)) := by
  rintro ((a|(a|a))|a) ((b|(b|b))|b) h <;> simp_all [reassociate]

/-- The mixed companion tower is independent even over the full
derivative field of all three fifth-power companions. -/
theorem mixed_towers_over_fifth_field (a : ℕ)
    (P Q S T : ℕ → ℕ) (hpq : ∀ i, P i < Q i)
    (hu : ∀ i, i+3 < (P i+4)/2)
    (hst : ∀ i, S i < T i) (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent FifthCompanionJets.Field (towerValues a P Q S T) := by
  have h : AlgebraicIndependent K
      (Sum.elim (towerValues a P Q S T) (coordinates (fun _ => 0))) := by
    have h := (twelve_jets_with_mixed_towers (fun _ => 0) a P Q S T hpq hu hst hw).comp
      reassociate reassociate_injective
    convert h using 1
    funext z
    rcases z with ((z|(z|z))|z) <;> rfl
  have hi := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp h).2
  have hg : IntermediateField.adjoin K (Set.range (coordinates (fun _ => 0))) =
      FifthCompanionJets.Field := by
    change IntermediateField.adjoin K (Set.range (fun p : Fin 3 × Fin 4 =>
      jet (ordinaryCompanion 5 p.1.val) (0+p.2.val))) = _
    simpa only [Nat.zero_add] using
      FifthCompanionJets.twelve_laurent_jets_generate
  have transfer (E : IntermediateField K L) (hE : E = FifthCompanionJets.Field)
      (hh : AlgebraicIndependent E (towerValues a P Q S T)) :
      AlgebraicIndependent FifthCompanionJets.Field (towerValues a P Q S T) := by
    subst E
    exact hh
  exact transfer _ hg hi

end
end BinomialPowerSums.FifthCompanionMixed
