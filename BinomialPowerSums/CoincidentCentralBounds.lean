import Mathlib.Data.Nat.Choose.Vandermonde
import Lean.Elab.Tactic.Omega

/-! # Strict growth of the largest entries of Pascal's triangle

The central entry at a sum of two positive row indices is strictly
larger than the product of the two central entries.  This strictness
separates the leading exponential term of a harmonic quotient from
all the terms introduced by division by its seed.
-/

namespace BinomialPowerSums.Coincident.HarmonicRank
open Finset

def peak (n : ℕ) : ℕ := n.choose (n / 2)

theorem peak_pos (n : ℕ) : 0 < peak n :=
  Nat.choose_pos (Nat.div_le_self n 2)

theorem choose_le_peak (n k : ℕ) : n.choose k ≤ peak n :=
  Nat.choose_le_middle k n

@[simp] theorem peak_zero : peak 0 = 1 := rfl
@[simp] theorem peak_one : peak 1 = 1 := rfl

/-- Strict supermultiplicativity, including odd row indices. -/
theorem peak_mul_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    peak a * peak b < peak (a + b) := by
  let i := a - a / 2
  let j := b / 2
  have hi : 0 < i := by dsimp [i]; omega
  have hia : i ≤ a := Nat.sub_le _ _
  have hjb : j + 1 ≤ b := by dsimp [j]; omega
  have hc : a.choose i = peak a := by
    exact Nat.choose_symm (Nat.div_le_self a 2)
  have h₁ : (i,j) ∈ antidiagonal (i+j) := mem_antidiagonal.mpr rfl
  have h₂ : (i-1,j+1) ∈ antidiagonal (i+j) := mem_antidiagonal.mpr (by omega)
  have hne : (i,j) ≠ (i-1,j+1) := by intro h; have := congrArg Prod.snd h; omega
  have hpair : {(i,j),(i-1,j+1)} ⊆ antidiagonal (i+j) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hpair
    (fun x _ _ ↦ Nat.zero_le (a.choose x.1 * b.choose x.2))
  have hp : 0 < a.choose (i-1) * b.choose (j+1) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos hjb)
  have he : peak a * peak b < (a+b).choose (i+j) := by
    rw [Nat.add_choose_eq]
    have hsum : (∑ x ∈ ({(i,j),(i-1,j+1)} : Finset (ℕ × ℕ)),
        a.choose x.1 * b.choose x.2) =
        peak a * peak b + a.choose (i-1) * b.choose (j+1) := by
      rw [sum_pair hne]
      simp only [hc]
      rfl
    rw [hsum] at hs
    omega
  exact he.trans_le (choose_le_peak (a+b) (i+j))

theorem peak_lt_succ {n : ℕ} (hn : 0 < n) : peak n < peak (n+1) := by
  simpa only [peak_one,mul_one] using peak_mul_lt hn (by decide : 0 < 1)

theorem peak_strictMonoOn : StrictMonoOn peak (Set.Ici 1) := by
  intro a ha b hb hab
  induction b, hab using Nat.le_induction with
  | base => exact peak_lt_succ ha
  | succ b h ih => exact (ih (by change 1 ≤ b; omega)).trans (peak_lt_succ (by omega))

theorem one_lt_peak {n : ℕ} (hn : 2 ≤ n) : 1 < peak n := by
  exact peak_strictMonoOn (by simp) (by simpa using (show 1 ≤ n by omega)) hn

end BinomialPowerSums.Coincident.HarmonicRank
