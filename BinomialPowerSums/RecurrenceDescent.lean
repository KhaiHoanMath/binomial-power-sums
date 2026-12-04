import BinomialPowerSums.UpperBounds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! # Rational descent of polynomial recurrences

For a rational sequence, every complex polynomial recurrence gives a rational
polynomial recurrence with the same shift width. A rational-linear functional
can be chosen to detect a nonzero coefficient in each endpoint simultaneously.
-/

namespace BinomialPowerSums

open Finset Polynomial

/-- Project each complex coefficient onto a rational coordinate. -/
noncomputable def projectPoly (φ : Module.Dual ℚ ℂ) (p : ℂ[X]) : ℚ[X] :=
  ofFinsupp ⟨p.toFinsupp.coeff.mapRange φ φ.map_zero⟩

@[simp] theorem projectPoly_coeff (φ : Module.Dual ℚ ℂ) (p : ℂ[X]) (k : ℕ) :
    (projectPoly φ p).coeff k = φ (p.coeff k) := rfl

/-- Rational-linear projection commutes with evaluation at an integer index. -/
theorem projectPoly_eval (φ : Module.Dual ℚ ℂ) (p : ℂ[X]) (n : ℕ) :
    (projectPoly φ p).eval (n:ℚ) = φ (p.eval (n:ℂ)) := by
  have hdeg : (projectPoly φ p).natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp [coeff_eq_zero_of_natDegree_lt hk]
  rw [eval_eq_sum_range (p := p), eval_eq_sum_range' (p := projectPoly φ p) (n := p.natDegree+1) (by omega)]
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  have H := φ.map_smul ((n:ℚ)^k) (p.coeff k)
  simpa [Algebra.smul_def, mul_comm] using H.symm

private theorem exists_dual_ne_zero_pair {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : Module.Dual ℚ ℂ, f x ≠ 0 ∧ f y ≠ 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hx
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℚ hy
  by_cases h₁ : f y = 0
  · by_cases h₂ : g x = 0
    · exact ⟨f+g, by simpa [h₂], by simpa [h₁]⟩
    · exact ⟨g,h₂,hg⟩
  · exact ⟨f,hf,h₁⟩

/-- A complex recurrence for a rational sequence descends without losing
either endpoint, even when the given width is not minimal. -/
theorem HasPolynomialRecurrence.to_rational {u : ℕ → ℚ} {d : ℕ}
    (h : HasPolynomialRecurrence (fun n => (u n : ℂ)) d) :
    HasPolynomialRecurrence u d := by
  obtain ⟨P,h₀,hd,N,h⟩ := h
  obtain ⟨φ,hφ₀,hφd⟩ := exists_dual_ne_zero_pair
    (leadingCoeff_ne_zero.mpr h₀) (leadingCoeff_ne_zero.mpr hd)
  have hne (p : ℂ[X]) (hp : φ p.leadingCoeff ≠ 0) : projectPoly φ p ≠ 0 := by
    intro hz
    have he := congrArg (fun Q : ℚ[X] => Q.coeff p.natDegree) hz
    change φ (p.coeff p.natDegree) ≠ 0 at hp
    apply hp
    simpa only [projectPoly_coeff, coeff_zero] using he
  refine ⟨fun j => projectPoly φ (P j), hne _ hφ₀, hne _ hφd, N, fun n hn => ?_⟩
  have he (j : ℕ) : φ ((P j).eval (n:ℂ) * (u (n+j):ℂ)) =
      (projectPoly φ (P j)).eval (n:ℚ) * u (n+j) := by
    rw [projectPoly_eval]
    simpa [Algebra.smul_def, mul_comm] using φ.map_smul (u (n+j)) ((P j).eval (n:ℂ))
  simpa only [map_sum, map_zero, he] using congrArg φ (h n hn)

/-- Extending the coefficient field from rationals to complex numbers
preserves the least recurrence width of a rational sequence. -/
theorem leastRecurrenceOrder_rational_iff_complex (u : ℕ → ℚ) (d : ℕ) :
    HasLeastRecurrenceOrder u d ↔ HasLeastRecurrenceOrder (fun n => (u n : ℂ)) d :=
  ⟨fun h => ⟨h.1.of_rational, fun _ hk => h.2 hk.to_rational⟩,
    fun h => ⟨h.1.to_rational, fun _ hk => h.2 hk.of_rational⟩⟩

end BinomialPowerSums
