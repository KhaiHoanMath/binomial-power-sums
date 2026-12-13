import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Denominators of rational logarithmic derivatives

A rational series satisfying a polynomial equation has reduced denominator
dividing the leading coefficient of that equation. When the series equals
`A'/A`, multiplication by this coefficient gives a polynomial of degree
at most that of the coefficient, independently of the degree of `A`.
The argument is valid also in positive characteristic.
-/

namespace BinomialPowerSums.LucasRelations
open Polynomial Finset
open scoped PowerSeries
noncomputable section

variable {K : Type} [Field K] {d : ℕ} {g : K⟦X⟧}

private theorem reduce_fraction {A B : K[X]} (ha : A ≠ 0)
    (he : (A : K⟦X⟧) * g = (B : K⟦X⟧)) :
    ∃ D N : K[X], IsCoprime D N ∧ (D : K⟦X⟧) * g = (N : K⟦X⟧) := by
  classical
  let := EuclideanDomain.gcdMonoid K[X]
  let c := GCDMonoid.gcd B A
  have hc : c ≠ 0 := gcd_ne_zero_of_right ha
  refine ⟨A / c, B / c, (isCoprime_div_gcd_div_gcd ha).symm, ?_⟩
  apply mul_left_cancel₀ (Polynomial.coe_eq_zero_iff.not.mpr hc)
  rw [← mul_assoc, ← Polynomial.coe_mul, ← Polynomial.coe_mul,
    EuclideanDomain.mul_div_cancel' hc (gcd_dvd_right B A),
    EuclideanDomain.mul_div_cancel' hc (gcd_dvd_left B A), he]

private theorem homogenize (P : Fin (d+1) → K[X])
    (hP : ∑ i, (P i : K⟦X⟧) * g ^ i.val = 0)
    {D N : K[X]} (h : (D : K⟦X⟧) * g = (N : K⟦X⟧)) :
    ∑ i, (P i * N ^ i.val) * D ^ (d - i.val) = 0 := by
  apply Polynomial.coe_eq_zero_iff.mp
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Eq.trans (sum_congr rfl ?_) (show
    ∑ i, ((P i : K⟦X⟧) * g ^ i.val) * (D : K⟦X⟧)^d = 0 by
      rw [← sum_mul, hP, zero_mul])
  intro i _
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_pow, ← h, mul_pow]
  have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  rw [show (D : K⟦X⟧)^d = (D : K⟦X⟧)^i.val * (D : K⟦X⟧)^(d-i.val) by
    rw [← pow_add, Nat.add_sub_of_le hi]]
  ring

private theorem denominator_dvd (P : Fin (d+1) → K[X])
    (hP : ∑ i, (P i : K⟦X⟧) * g ^ i.val = 0)
    {D N : K[X]} (hc : IsCoprime D N) (h : (D : K⟦X⟧) * g = (N : K⟦X⟧)) :
    D ∣ P (Fin.last d) := by
  have he := homogenize P hP h
  rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one] at he
  have hd : D ∣ ∑ i : Fin d, (P i.castSucc * N ^ i.val) * D ^ (d - i.val) := by
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (dvd_pow_self D (Nat.sub_pos_of_lt i.isLt).ne') _
  apply (hc.pow_right (n := d)).dvd_of_dvd_mul_right
  exact (dvd_add_right hd).mp (he ▸ dvd_zero D)

/-- Clearing the leading coefficient in a polynomial relation for `A'/A`
gives a polynomial of uniformly bounded degree. The leading coefficient
may itself vanish after reduction. -/
theorem log_degree_bound (P : Fin (d+1) → K[X])
    (hP : ∑ i, (P i : K⟦X⟧) * g ^ i.val = 0)
    {A : K[X]} (ha : A ≠ 0) (he : (A : K⟦X⟧) * g = (A.derivative : K⟦X⟧)) :
    ∃ B : K[X], ((P (Fin.last d)) : K⟦X⟧) * g = (B : K⟦X⟧) ∧
      B.natDegree ≤ (P (Fin.last d)).natDegree := by
  obtain ⟨D,N,hc,h⟩ := reduce_fraction ha he
  obtain ⟨U,hU⟩ := denominator_dvd P hP hc h
  let B := U * N
  have hb : ((P (Fin.last d)) : K⟦X⟧) * g = (B : K⟦X⟧) := by
    rw [hU, mul_comm D, Polynomial.coe_mul, mul_assoc, h]
    exact (Polynomial.coe_mul _ _).symm
  refine ⟨B,hb,?_⟩
  by_cases hz : B = 0
  · simp [hz]
  have hx : B * A = P (Fin.last d) * A.derivative := by
    apply Polynomial.coe_injective K
    rw [Polynomial.coe_mul B A, Polynomial.coe_mul (P (Fin.last d)), ← hb, ← he]
    ring
  have hm : (B * A).natDegree ≤ (P (Fin.last d)).natDegree + A.derivative.natDegree := by
    rw [hx]
    exact natDegree_mul_le
  rw [natDegree_mul hz ha] at hm
  have hA := natDegree_derivative_le A
  omega

end
end BinomialPowerSums.LucasRelations
