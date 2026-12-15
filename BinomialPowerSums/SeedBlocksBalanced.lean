import BinomialPowerSums.OrdinaryCriticalSpectrum
import BinomialPowerSums.SeedBlocksLattice

/-!
# Regularity at infinity from the recurrence spectrum

The constant coefficient of the top characteristic polynomial is
nonzero. In the differential equation of the recurrence this gives
a top Euler column of maximum degree in z, even when the order exceeds
the minimal differential order. We retain this extra degree information
in the falling-factorial construction of OrdinaryCriticalSymbols.
-/

namespace BinomialPowerSums.PascalRows

open Polynomial Finset Filter Moment Spectra ComplexSeed
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} {u : ℕ → ℂ}

def Balanced (u : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (Q : Fin (d+1) → ℂ[X]), 0 < d ∧ Q (Fin.last d) ≠ 0 ∧
    (∀ j, (Q j).natDegree ≤ (Q (Fin.last d)).natDegree) ∧
    (∑ j, ((Q j * X^j.val : ℂ[X]) : ℂ⟦X⟧) *
      (PowerSeries.derivative ℂ)^[j.val] (PowerSeries.mk u)) = 0

private theorem balanced_of_recurrence (u : ℕ → ℂ)
    (p : Fin (m+1) → ℂ[X]) (hp : ∀ i,(p i).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ) * u (n+i.val) = 0)
    (hconst : (p 0).coeff D ≠ 0) : Balanced u := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  let M := N + m + 1
  choose c hc he using translated_rows p hp M
  let Q (j : Fin (D+M+1)) := ∑ i, C (c i j) * X^(m-i.val)
  have hdeg (j) : (Q j).natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; omega)
  have hcoeff : (Q (Fin.last (D+M))).coeff m = (p 0).coeff D := by
    unfold Q
    rw [finsetSum_coeff,sum_eq_single (0 : Fin (m+1))]
    · simp [hc]
    · intro i _ hi
      have ht : 0 < i.val := Nat.pos_of_ne_zero (fun he => hi (Fin.ext he))
      rw [coeff_C_mul,coeff_X_pow,if_neg (by omega),mul_zero]
    · simp
  have hn : Q (Fin.last (D+M)) ≠ 0 := fun h => hconst (by rw [← hcoeff,h,coeff_zero])
  refine ⟨D+M,Q,by unfold M; omega,hn,
    fun j => (hdeg j).trans (le_natDegree_of_ne_zero (hcoeff.symm ▸ hconst)),?_⟩
  ext n
  rw [map_sum,map_zero]
  simp only [Q,← Polynomial.coeToPowerSeries.ringHom_apply,map_sum,map_mul,map_pow]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_X,
    sum_mul,map_sum]
  rw [sum_comm]
  let T (i : Fin (m+1)) := if m-i.val ≤ n then
    (p i).eval (((n-(m-i.val):ℕ):ℂ)-i.val) * u (n-(m-i.val)) else 0
  have ht (i : Fin (m+1)) :
      (∑ j : Fin (D+M+1), PowerSeries.coeff n
        (PowerSeries.C (c i j) * PowerSeries.X^(m-i.val) * PowerSeries.X^j.val *
          (PowerSeries.derivative ℂ)^[j.val] (PowerSeries.mk u))) =
        (descPochhammer ℂ M).eval (n : ℂ) * T i := by
    simp only [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul' (n:=m-i.val)]
    by_cases hi : m-i.val ≤ n
    · simp only [T,hi,if_true,falling_coeff,← mul_assoc,← sum_mul,← he]
      rw [← Nat.cast_add,Nat.sub_add_cancel hi,mul_assoc]
    · simp only [T,if_neg hi,mul_zero,sum_const_zero]
  refine Eq.trans (sum_congr rfl fun i _ => ht i) ?_
  rw [← mul_sum]
  by_cases hn : n < M
  · rw [descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_zero_iff_lt.mpr hn,
      Nat.cast_zero,zero_mul]
  apply mul_eq_zero.mpr
  right
  rw [← hN (n-m) (by unfold M at hn; omega)]
  apply sum_congr rfl
  intro i _
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  have hm : m ≤ n := by unfold M at hn; omega
  rw [show T i = _ from if_pos (show m-i.val ≤ n by omega),
    show n-(m-i.val) = n-m+i.val by omega,Nat.cast_add,add_sub_cancel_right]


theorem balanced_of_spectrum (v : Fin m → ℂ) (hv : ∀ i, v i ≠ 0)
    (hm : HasPolynomialRecurrence u m)
    (hs : ∀ p : Fin (m+1) → ℂ[X], (∃ i, p i ≠ 0) →
      (∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ) * u (n+i.val) = 0) →
      ∃ c : ℂ, c ≠ 0 ∧ leadingColumn p (OreSymbol.maxDegree p) =
        C c * ∏ k, (X - C (v k))) :
    Balanced u := by
  obtain ⟨q,hq,_,N,hN⟩ := hm
  let p (i : Fin (m+1)) := q i.val
  have h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ) * u (n+i.val) = 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [← Fin.sum_univ_eq_sum_range] using hN n hn
  obtain ⟨c,hc,hcol⟩ := hs p ⟨0,hq⟩ h
  apply balanced_of_recurrence u p (OreSymbol.degree_le_max p) h
  have he := congrArg (Polynomial.eval 0) hcol
  have hn : (C c * ∏ k, (X - C (v k))).eval 0 ≠ 0 := by
    simp only [eval_mul,eval_prod,eval_sub,eval_C,eval_X,zero_sub]
    exact mul_ne_zero hc (prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hv i)))
  rw [← he,leadingColumn,eval_finsetSum,sum_eq_single (0 : Fin (m+1))] at hn
  · simpa using hn
  · intro i _ hi
    simp [zero_pow (show i.val ≠ 0 from fun he => hi (Fin.ext he))]
  · simp

theorem ordinary_balanced (r : ℕ) (hr : 2 ≤ r) : Balanced (ordinarySeries r) := by
  have hp : 0 < r := by omega
  exact balanced_of_spectrum (fun j : Fin ((r+1)/2) => (ordinaryValue r j : ℂ))
    (fun j => Complex.ofReal_ne_zero.mpr (ordinaryValue_ne_zero r j))
    (ordinary_least_order r hp).1 (ordinary_minimal_characteristic hp)

theorem alternating_balanced (r : ℕ) (hr : 2 ≤ r) : Balanced (alternatingSeries r) :=
  balanced_of_spectrum (fun j : Fin (r/2) => (alternatingValue r j : ℂ))
    (fun j => Complex.ofReal_ne_zero.mpr (alternatingValue_pos r j).ne')
    (alternating_least_order hr).1 (alternating_minimal_characteristic hr)

end
end BinomialPowerSums.PascalRows
