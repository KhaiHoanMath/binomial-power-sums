import BinomialPowerSums.ArithmeticTransfer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FieldSimp

/-! # Transfer for rational-function shift coefficients -/

namespace BinomialPowerSums.ArithmeticTransfer

open Filter
open scoped BigOperators

/-- Nonzero complex polynomials have finitely many roots along the natural
numbers. -/
theorem eventually_eval_ne_zero {P : Polynomial ℂ} (h : P ≠ 0) :
    ∀ᶠ n : ℕ in atTop, P.eval (n:ℂ) ≠ 0 := by
  have hf := (Polynomial.finite_setOfPred_isRoot h).preimage
    (show Set.InjOn (fun n : ℕ => (n:ℂ)) _ from Nat.cast_injective.injOn)
  exact atTop_le_cofinite hf.compl_mem_cofinite

/-- A single polynomial clears every denominator in a finite family on a
common tail. Clearing preserves exactly which operator coefficients are nonzero. -/
theorem clear_rational_coefficients {ι : Type*} [Fintype ι] (Q : ι → RatFunc ℂ) :
    ∃ (D : Polynomial ℂ) (_ : D ≠ 0) (P : ι → Polynomial ℂ),
      (∀ i, P i ≠ 0 ↔ Q i ≠ 0) ∧
        ∀ᶠ n : ℕ in atTop, ∀ i, (P i).eval (n:ℂ) =
          D.eval (n:ℂ) * RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) := by
  classical
  let D := ∏ i, (Q i).denom
  let P (i : ι) := (Q i).num * ∏ j ∈ Finset.univ.erase i, (Q j).denom
  have avail : ∀ᶠ n : ℕ in atTop, ∀ i, (Q i).denom.eval (n:ℂ) ≠ 0 :=
    Filter.eventually_all.2 (fun i => eventually_eval_ne_zero (Q i).denom_ne_zero)
  have hcoef (n : ℕ) (i : ι) (hi : (Q i).denom.eval (n:ℂ) ≠ 0) :
      (P i).eval (n:ℂ) = D.eval (n:ℂ) * RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) := by
    have hD : D = (Q i).denom * ∏ j ∈ Finset.univ.erase i, (Q j).denom :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    simp only [P, hD, Polynomial.eval_mul, RatFunc.eval, Polynomial.eval₂_id]
    field_simp [hi]
  refine ⟨D, Finset.prod_ne_zero_iff.mpr (fun i _ => (Q i).denom_ne_zero), P, ?_, ?_⟩
  · intro i
    have hd : ∏ j ∈ Finset.univ.erase i, (Q j).denom ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => (Q j).denom_ne_zero)
    simp [P, hd, RatFunc.num_eq_zero_iff]
  · exact avail.mono (fun n hn i => hcoef n i (hn i))

/-- Every rational-function annihilator of a nontrivial combination of the
companions annihilates the original sequence eventually. -/
theorem transfer_rational {q : ℕ} {ι : Type*} [Fintype ι]
    (f : ℕ → ℚ) (u : Fin q → ℕ → ℚ) (w : Fin q → ℕ) (d : Fin q → ℚ)
    (hw : StrictMono w) (hd : ∀ j, d j ≠ 0)
    (hres : ∀ j k, Tracks (fun p => (p : ℚ)^(w j) * u j (p+k)) (d j * f k))
    (c : Fin q → ℂ) (hc : ∃ j, c j ≠ 0)
    (Q : ι → RatFunc ℂ) (s : ι → ℕ)
    (hz : ∀ᶠ n : ℕ in atTop,
      ∑ i, RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) *
          (∑ j, c j * (u j (n+s i) : ℂ)) = 0) :
    ∀ᶠ n : ℕ in atTop,
      ∑ i, RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) * (f (n+s i) : ℂ) = 0 := by
  obtain ⟨D,hD,P,_,avail⟩ := clear_rational_coefficients Q
  have hclear (n : ℕ) (hn : ∀ i, (P i).eval (n:ℂ) = D.eval (n:ℂ) *
      RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i)) (v : ℕ → ℂ) :
      ∑ i, (P i).eval (n:ℂ) * v (n+s i) = D.eval (n:ℂ) *
      ∑ i, RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) * v (n+s i) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn i, mul_assoc]
  have hz' : ∀ᶠ n : ℕ in atTop,
      ∑ i, (P i).eval (n:ℂ) * (∑ j, c j * (u j (n+s i) : ℂ)) = 0 := by
    filter_upwards [hz, avail] with n h₁ h₂
    rw [hclear n h₂ (fun k => ∑ j, c j * (u j k : ℂ)), h₁, mul_zero]
  have hy := transfer_polynomial f u w d hw hd hres c hc P s hz'
  filter_upwards [avail, eventually_eval_ne_zero hD] with n hn hne
  have he := hy n
  rw [hclear n hn (fun k => (f k : ℂ))] at he
  exact (mul_eq_zero.mp he).resolve_left hne

end BinomialPowerSums.ArithmeticTransfer
