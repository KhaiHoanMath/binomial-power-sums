import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Even part of a homogeneous binary form

On a homogeneous degree-`d` form the exponent of the second variable
uniquely determines the exponent of the first. Averaging the evaluations
at `v` and `−v` keeps exactly the even columns. The pure second-variable
coefficient is also the value at `(0,1)`.
-/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Finset MvPolynomial

/-- Expansion of the even part of a rational homogeneous binary form. -/
theorem binary_even (d : ℕ) (f : MvPolynomial (Fin 2) ℚ) (hf : f.IsHomogeneous d) :
    ∃ q : ℕ → ℚ, q d = MvPolynomial.eval ![0,1] f ∧ ∀ a v : ℚ,
      (MvPolynomial.eval ![a,v] f + MvPolynomial.eval ![a,-v] f)/2 =
        ∑ h ∈ Finset.range (d/2+1), q (2*h)*a^(d-2*h)*v^(2*h) := by
  classical
  let q (e : ℕ) := ∑ m ∈ f.support, if m 1 = e then f.coeff m else 0
  have he (a v : ℚ) : MvPolynomial.eval ![a,v] f =
      ∑ m ∈ f.support, f.coeff m * a^(m 0) * v^(m 1) := by
    rw [MvPolynomial.eval_eq']
    apply sum_congr rfl
    intro m _
    simp [Fin.prod_univ_two, mul_assoc]
  have hd (m : Fin 2 →₀ ℕ) (hm : m ∈ f.support) : m 0 + m 1 = d := by
    rw [hf.degree_eq_sum_deg_support hm]
    have h := Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl)
    simpa [Finsupp.sum, Fin.sum_univ_two] using h.symm
  refine ⟨q,?_,?_⟩
  · rw [he]
    apply sum_congr rfl
    intro m hm
    have hh := hd m hm
    by_cases h : m 1=d
    · simp [h,show m 0=0 by omega]
    · simp [h,show m 0≠0 by omega]
  · intro a v
    rw [he, he, ← sum_add_distrib, sum_div]
    simp only [q, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have hh := hd m hm
    rcases Nat.even_or_odd' (m 1) with ⟨k,hk|hk⟩
    · have hk' : k ∈ range (d/2+1) := mem_range.mpr (by omega)
      rw [sum_eq_single k]
      · rw [hk, if_pos rfl, show d-2*k=m 0 by omega, pow_mul (-v), neg_sq, ← pow_mul]
        ring
      · intro b _ hb
        simp only [if_neg (by omega : m 1 ≠ 2*b), zero_mul]
      · exact fun h ↦ (h hk').elim
    · rw [sum_eq_zero (fun b _ ↦ by simp only [if_neg (by omega : m 1 ≠ 2*b), zero_mul])]
      have ho : Odd (m 1) := ⟨k,hk⟩
      rw [ho.neg_pow]
      ring

end BinomialPowerSums.OrdinaryDigitExpansion
