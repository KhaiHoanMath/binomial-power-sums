import BinomialPowerSums.LeastDifferentialOrder
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # The least differential operator and its cyclic module

The derivatives below the least order are independent. Consequently the
leading coefficient can be normalized to one, and the lower coefficients
are then unique. Rational coefficients may have poles at zero.
-/

namespace BinomialPowerSums.DifferentialBound

open DifferentialEquation Finset
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
noncomputable section

local notation "K" => RatFunc ℚ
local notation "L" => LaurentSeries ℚ

/-- The formal derivative of the indicated order in the ambient Laurent field. -/
def laurentJet (f : Series) (n : ℕ) : L :=
  (((PowerSeries.derivative ℚ)^[n]) f : Series)

/-- A least-order equation has independent derivatives below its order. -/
theorem independent_jets_of_least {μ : ℕ} {f : Series}
    (hμ : IsLeast {k | HasRationalOrderAtMost k f} μ) :
    LinearIndependent K (fun i : Fin μ ↦ laurentJet f i.val) := by
  cases μ with
  | zero => exact linearIndependent_empty_type
  | succ n =>
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    by_contra hi
    have hrel : HasRationalOrderAtMost n f := ⟨a, ⟨i, hi⟩, ha⟩
    exact (Nat.not_succ_le_self n) (hμ.2 hrel)

private theorem unique_monic_relation {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {μ : ℕ} (v : ℕ → V) (hind : LinearIndependent F (fun i : Fin μ ↦ v i))
    (hnontrivial : ∃ a : Fin (μ + 1) → F, (∃ i, a i ≠ 0) ∧ ∑ i, a i • v i = 0) :
    ∃! b : Fin (μ + 1) → F, b (Fin.last μ) = 1 ∧ ∑ i, b i • v i = 0 := by
  have hz (a : Fin (μ + 1) → F) (hsum : ∑ i, a i • v i = 0)
      (hl : a (Fin.last μ) = 0) : ∀ i, a i = 0 := by
    rw [Fin.sum_univ_castSucc, hl, zero_smul, add_zero] at hsum
    exact Fin.lastCases hl (Fintype.linearIndependent_iff.mp hind _ hsum)
  obtain ⟨a, ⟨i, hi⟩, ha⟩ := hnontrivial
  have hlead : a (Fin.last μ) ≠ 0 := fun h ↦ hi (hz a ha h i)
  let b (j : Fin (μ + 1)) := (a (Fin.last μ))⁻¹ * a j
  have hb : b (Fin.last μ) = 1 := inv_mul_cancel₀ hlead
  have hsum : ∑ j, b j • v j = 0 := by
    simp only [b, mul_smul, ← Finset.smul_sum, ha, smul_zero]
  refine ⟨b, ⟨hb, hsum⟩, ?_⟩
  rintro c ⟨hc, hc0⟩
  have hdiff : ∑ j, (c j - b j) • v j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hc0, hsum, sub_zero]
  funext j
  exact sub_eq_zero.mp (hz _ hdiff (by rw [hc, hb, sub_self]) j)

/-- There is exactly one monic rational differential operator of the least
order. The zero series is included and has least monic operator 1. -/
theorem existsUnique_monic_of_least {μ : ℕ} {f : Series}
    (hμ : IsLeast {k | HasRationalOrderAtMost k f} μ) :
    ∃! a : Fin (μ + 1) → RatFunc ℚ,
      a (Fin.last μ) = 1 ∧ RationalOperatorAnnihilates a f := by
  exact unique_monic_relation (laurentJet f) (independent_jets_of_least hμ) hμ.1

end
end BinomialPowerSums.DifferentialBound
