import BinomialPowerSums.OrdinaryCriticalSymbols

/-!
# A simple leading zero at each reciprocal spectral point

The order of the equation may be higher than the least differential
order. The simple zeros away from zero follow from the characteristic
polynomial of the minimum-width recurrence in both families.
-/

namespace BinomialPowerSums.PascalRows

open Polynomial Finset Filter Moment Spectra ComplexSeed
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} {u : ℕ → ℂ}

def SimpleEquation (u : ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ (d : ℕ) (P : Fin (d+2) → ℂ[X]),
    (∑ j, (P j : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[j.val] (PowerSeries.mk u)) = 0 ∧
    (P (Fin.last (d+1))).eval z = 0 ∧
    (P (Fin.last (d+1))).derivative.eval z ≠ 0

theorem reciprocal_to_product (p : Fin (m+1) → ℂ[X])
    (v : Fin m → ℂ) (c : ℂ)
    (h : leadingColumn p D = C c * ∏ k, (X-C (v k))) :
    (∑ i, C ((p i).coeff D) * X^(m-i.val)) = C c * ∏ k, (1-C (v k)*X) := by
  apply mul_left_cancel₀ (X_ne_zero (R:=ℂ))
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_mul,eval_X]
  by_cases hx : x = 0
  · rw [hx,zero_mul,zero_mul]
  congr 1
  have he := congrArg (Polynomial.eval x⁻¹) h
  simp only [leadingColumn,eval_finsetSum,eval_prod,eval_mul,eval_X,eval_pow,eval_C,
    eval_sub,eval_one] at he ⊢
  calc
    _ = x^m * (∑ i, (p i).coeff D * x⁻¹^i.val) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hi := Nat.sub_add_cancel (show i.val ≤ m by omega)
      rw [inv_pow,← div_eq_mul_inv,mul_div_assoc']
      apply (eq_div_iff (pow_ne_zero _ hx)).mpr
      rw [mul_assoc,← pow_add,hi,mul_comm]
    _ = _ := by
      rw [he,mul_left_comm,show x^m = ∏ _ : Fin m, x from by simp,← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [mul_sub,mul_inv_cancel₀ hx,mul_comm]

private theorem spectral_derivative (v : Fin m → ℂ) (hv : Function.Injective v)
    (c : ℂ) (hc : c ≠ 0) (i : Fin m) (hi : v i ≠ 0) (d : ℕ) :
    let P := (C c * ∏ k, (1-C (v k)*X)) * X^d
    P.eval (v i)⁻¹ = 0 ∧ P.derivative.eval (v i)⁻¹ ≠ 0 := by
  let S := univ.erase i
  let R : ℂ[X] := C c * (∏ k ∈ S, (1-C (v k)*X)) * X^d
  have hR : R.eval (v i)⁻¹ ≠ 0 := by
    simp only [R,eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_pow,eval_X]
    refine mul_ne_zero (mul_ne_zero hc <| prod_ne_zero_iff.mpr fun j hj => ?_)
      (pow_ne_zero _ (inv_ne_zero hi))
    apply sub_ne_zero.mpr
    intro he
    rw [← div_eq_mul_inv,eq_div_iff hi,one_mul] at he
    exact (ne_of_mem_erase hj) (hv he.symm)
  have he : (C c * ∏ k, (1-C (v k)*X)) * X^d = (1-C (v i)*X) * R := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    unfold R S
    ring
  dsimp only
  rw [he]
  simp [eval_mul,derivative_mul,hi,hR]

theorem simple_of_spectrum (v : Fin m → ℂ) (hv : Function.Injective v)
    (hm : HasPolynomialRecurrence u m)
    (hs : ∀ p : Fin (m+1) → ℂ[X], (∃ i, p i ≠ 0) →
      (∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ) * u (n+i.val) = 0) →
      ∃ c : ℂ, c ≠ 0 ∧ leadingColumn p (OreSymbol.maxDegree p) =
        C c * ∏ k, (X - C (v k))) (z : ℂ) (hz : z ≠ 0) :
    SimpleEquation u z := by
  obtain ⟨q,hq,_,N,hN⟩ := hm
  let p (i : Fin (m+1)) := q i.val
  have h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ) * u (n+i.val) = 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [← Fin.sum_univ_eq_sum_range] using hN n hn
  obtain ⟨c,hc,hcol⟩ := hs p ⟨0,hq⟩ h
  obtain ⟨d,P,hP,hL⟩ := leading_equation u p (OreSymbol.degree_le_max p) h
  rw [reciprocal_to_product p v c hcol] at hL
  by_cases hroot : ∃ i, v i * z = 1
  · obtain ⟨i,hi⟩ := hroot
    have hn := left_ne_zero_of_mul (show v i * z ≠ 0 from by rw [hi]; exact one_ne_zero)
    refine ⟨d,P,hP,?_⟩
    rw [hL,show z = (v i)⁻¹ from eq_inv_of_mul_eq_one_right hi]
    exact spectral_derivative v hv c hc i hn (d+1)
  have hn : (P (Fin.last (d+1))).eval z ≠ 0 := by
    rw [hL]
    simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_pow,eval_X]
    refine mul_ne_zero (mul_ne_zero hc <| prod_ne_zero_iff.mpr fun j _ => ?_) (pow_ne_zero _ hz)
    exact sub_ne_zero.mpr (fun h => hroot ⟨j,h.symm⟩)
  refine ⟨d,fun j => (X-C z)*P j,?_,?_,?_⟩
  · simp only [Polynomial.coe_mul,mul_assoc,← mul_sum,hP,mul_zero]
  · simp
  · simpa [derivative_mul] using hn

theorem ordinary_simple_equation (r : ℕ) (hr : 2 ≤ r) (z : ℂ) (hz : z ≠ 0) :
    SimpleEquation (ordinarySeries r) z := by
  have hp : 0 < r := by omega
  refine simple_of_spectrum (u:=ordinarySeries r) (fun j : Fin ((r+1)/2) => (ordinaryValue r j : ℂ)) ?_
    (ordinary_least_order r hp).1 (ordinary_minimal_characteristic hp) z hz
  exact fun x y h => (ordinary_abs_strictAnti r).injective
    (congrArg abs (Complex.ofReal_injective h))

theorem alternating_simple_equation (r : ℕ) (hr : 2 ≤ r) (z : ℂ) (hz : z ≠ 0) :
    SimpleEquation (alternatingSeries r) z :=
  simple_of_spectrum (u:=alternatingSeries r) (fun j : Fin (r/2) => (alternatingValue r j : ℂ))
    (Complex.ofReal_injective.comp (alternating_strictAnti r).injective)
    (alternating_least_order hr).1 (alternating_minimal_characteristic hr) z hz

end
end BinomialPowerSums.PascalRows
