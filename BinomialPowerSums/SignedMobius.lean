import BinomialPowerSums.SignedForm
import BinomialPowerSums.SignedBernstein
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! # Vanishing of the signed homogeneous residual from the row p+1

After cancellation of a power of X+1, divisibility by Xʳ makes a degree-r
polynomial a scalar monomial. All its nonconstant summands have a double
zero at −1, forcing that scalar to vanish by differentiation.
-/

namespace BinomialPowerSums.SignedMobius

open Polynomial Finset

private theorem factor_form {d r : ℕ} (hd : d+1<r) (c : ℕ → ℚ) :
    form d c (X+1) (X+1) - (X+1)^r * form d c (X+1) (X-1) =
      (X+1)^d * (C (∑ h ∈ range (d/2+1), c (2*h)) -
        ∑ h ∈ range (d/2+1), C (c (2*h))*(X+1)^(r-2*h)*(X-1)^(2*h)) := by
  rw [mul_sub,map_sum,Finset.mul_sum,Finset.mul_sum,form,form,Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro h hh
    have hh' := mem_range_succ_iff.mp hh
    rw [mul_assoc,←pow_add, Nat.sub_add_cancel (by omega : 2*h≤d),mul_comm]
  · apply sum_congr rfl
    intro h hh
    have hh' := mem_range_succ_iff.mp hh
    have he : (X+1:ℚ[X])^r*(X+1)^(d-2*h) = (X+1)^d*(X+1)^(r-2*h) := by
      simp only [←pow_add]
      congr 1
      omega
    linear_combination C (c (2*h)) * (X-1)^(2*h) * he

/-- The row congruence makes the full signed Bernstein sum vanish. -/
theorem sum_zero {r d : ℕ} (hd : d+1<r) (c : ℕ → ℚ)
    (hdiv : X^r ∣ form d c (X+1) (X+1) - (X+1)^r * form d c (X+1) (X-1)) :
    (∑ h ∈ range (d/2+1), C (c (2*h))*(X+1)^(r-2*h)*(X-1)^(2*h) : ℚ[X]) = 0 := by
  let S := ∑ h ∈ range (d/2+1), c (2*h)
  let B : ℚ[X] := ∑ h ∈ range (d/2+1), C (c (2*h))*(X+1)^(r-2*h)*(X-1)^(2*h)
  have hf : (X:ℚ[X])^r ∣ (X+1)^d*(C S-B) := by simpa only [factor_form hd] using hdiv
  have hcop : IsCoprime (X:ℚ[X]) (X+1) := ⟨-1,1,by ring⟩
  have hv := hcop.pow.dvd_of_dvd_mul_left hf
  have hdeg : B.natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro h hh
    have hh' := mem_range_succ_iff.mp hh
    have h₁ : (X+1:ℚ[X]).natDegree = 1 := by convert! natDegree_X_add_C (1:ℚ) using 1
    have h₂ : (X-1:ℚ[X]).natDegree = 1 := by convert! natDegree_X_sub_C (1:ℚ) using 1
    calc
      _ ≤ ((C (c (2*h))*(X+1)^(r-2*h):ℚ[X])).natDegree + ((X-1:ℚ[X])^(2*h)).natDegree := natDegree_mul_le
      _ ≤ ((C (c (2*h)):ℚ[X]).natDegree + ((X+1:ℚ[X])^(r-2*h)).natDegree) + _ := by gcongr; exact natDegree_mul_le
      _ = r := by simp [natDegree_pow,h₁,h₂]; omega
  have hh : C S - B = C (C S-B).leadingCoeff * X^r :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_pow r) hv (by
      rw [natDegree_X_pow]
      exact (natDegree_sub_le _ _).trans (max_le (by simp) hdeg))
  have hb2 : (X+1:ℚ[X])^2 ∣ B := by
    apply Finset.dvd_sum
    intro h hh'
    have hle := mem_range_succ_iff.mp hh'
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : 2 ≤ r-2*h)) _) _
  obtain ⟨W,hW⟩ := hb2
  have hv₀ : B.eval (-1) = 0 := by simp [hW]
  have hv₁ : B.derivative.eval (-1) = 0 := by simp [hW,derivative_mul,derivative_sq]
  have hdiff := congrArg (fun f : ℚ[X] => f.derivative.eval (-1)) hh
  simp only [derivative_sub,derivative_C,eval_sub,eval_zero,hv₁,sub_zero,derivative_C_mul_X_pow,
    eval_mul,eval_C,eval_pow,eval_X] at hdiff
  have hr : (r:ℚ) ≠ 0 := by exact_mod_cast (show r≠0 by omega)
  have hL : (C S-B).leadingCoeff = 0 := by
    simpa [mul_eq_zero,hr] using hdiff.symm
  rw [hL,map_zero,zero_mul,sub_eq_zero] at hh
  have hS : S = 0 := by simpa [←hh] using hv₀
  change B=0
  rw [←hh,hS,map_zero]

/-- A single polynomial divisibility obtained from the prime rows p+1
forces every coefficient of the even homogeneous residual to vanish. -/
theorem coefficients_zero {r d : ℕ} (hd : d+1<r) (c : ℕ → ℚ)
    (hdiv : X^r ∣ form d c (X+1) (X+1) - (X+1)^r * form d c (X+1) (X-1))
    (h : ℕ) (hh : 2*h≤d) : c (2*h)=0 :=
  SignedBernstein.coefficients_zero hd c (sum_zero hd c hdiv) h hh

end BinomialPowerSums.SignedMobius
