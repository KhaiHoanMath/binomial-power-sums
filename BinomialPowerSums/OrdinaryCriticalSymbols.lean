import BinomialPowerSums.MainTheorems
import BinomialPowerSums.OrdinaryCriticalEquation

/-!
# The leading symbol of the differential equation of a recurrence

Pass from a recurrence in forward shifts to ordinary derivatives. A
falling-factorial multiplier kills the exceptional rows and introduces
only a power of the variable in the leading coefficient. All nonzero
spectral roots are therefore retained with their multiplicities.
-/

namespace BinomialPowerSums.PascalRows

open Polynomial Finset Filter Moment
open scoped PowerSeries

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ}

private theorem falling_expand (p : ℂ[X]) (hp : p.natDegree ≤ D) :
    ∃ c : Fin (D+1) → ℂ, c (Fin.last D) = p.coeff D ∧
      ∀ x : ℂ, p.eval x = ∑ i, c i * (descPochhammer ℂ i.val).eval x := by
  induction D generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0,rfl,?_⟩
    intro x
    simp
    exact congrArg (Polynomial.eval x) (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp))
      |>.trans (by simp)
  | succ D ih =>
    let q := p - C (p.coeff (D+1)) * descPochhammer ℂ (D+1)
    have hq : q.natDegree ≤ D := by
      have hd : q.natDegree ≤ D+1 :=
        (natDegree_sub_le ..).trans (max_le hp
          ((natDegree_C_mul_le ..).trans (descPochhammer_natDegree ..).le))
      by_contra! hn
      have he : q.natDegree = D+1 := by omega
      have hz : q.coeff (D+1) = 0 := by
        have h0 : (descPochhammer ℂ (D+1)).coeff (D+1) = 1 := by
          calc _ = (descPochhammer ℂ (D+1)).leadingCoeff := by
                  rw [leadingCoeff,descPochhammer_natDegree]
               _ = _ := (monic_descPochhammer ..).leadingCoeff
        unfold q
        rw [coeff_sub,coeff_C_mul,h0,mul_one,sub_self]
      have hh : q = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, he,hz])
      simp [hh] at he
    obtain ⟨c,_,hc⟩ := ih q hq
    refine ⟨Fin.lastCases (p.coeff (D+1)) c, by simp, fun x => ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last,Fin.lastCases_castSucc,Fin.val_last,Fin.val_castSucc]
    rw [← hc]
    simp [q]

theorem translated_rows (p : Fin (m+1) → ℂ[X]) (hp : ∀ i,(p i).natDegree ≤ D)
    (N : ℕ) (i : Fin (m+1)) :
    ∃ c : Fin (D+N+1) → ℂ, c (Fin.last (D+N)) = (p i).coeff D ∧
      ∀ x : ℂ, (descPochhammer ℂ N).eval (x+(m-i.val:ℕ)) * (p i).eval (x-i.val) =
        ∑ j, c j * (descPochhammer ℂ j.val).eval x := by
  let q := taylor (-(i.val:ℂ)) (p i)
  let t := taylor ((m-i.val:ℕ):ℂ) (descPochhammer ℂ N)
  have hq : q.natDegree ≤ D := by simpa [q] using hp i
  have ht : t.natDegree = N := by simp [t]
  obtain ⟨c,hc,he⟩ := falling_expand (q*t)
    (natDegree_mul_le.trans (Nat.add_le_add hq ht.le))
  refine ⟨c,?_,fun x => ?_⟩
  · rw [hc,coeff_mul_add_eq_of_natDegree_le hq ht.le]
    have h : t.coeff N = 1 := by
      rw [← ht,coeff_natDegree]
      simpa [t] using (monic_descPochhammer ℂ N).leadingCoeff
    rw [h,mul_one]
    exact OreSymbol.coeff_translate _ _ (hp i) _
  · rw [← he,eval_mul,mul_comm]
    simp only [q,t,taylor_eval,sub_eq_add_neg]

/-- The leading polynomial may include apparent factors at zero. -/
theorem leading_equation (u : ℕ → ℂ)
    (p : Fin (m+1) → ℂ[X]) (hp : ∀ i,(p i).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ) * u (n+i.val) = 0) :
    ∃ (d : ℕ) (P : Fin (d+2) → ℂ[X]),
      (∑ j, (P j : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[j.val] (PowerSeries.mk u)) = 0 ∧
      P (Fin.last (d+1)) =
        (∑ i, C ((p i).coeff D) * X^(m-i.val)) * X^(d+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  let M := N + m + 1
  choose c hc he using translated_rows p hp M
  let P (j : Fin (D+M+1)) := (∑ i, C (c i j) * X^(m-i.val)) * X^j.val
  refine ⟨D + (N+m),P,?_,?_⟩
  case refine_2 =>
    change P (Fin.last (D+M)) = _ * X^(D+M)
    simp only [P,hc,Fin.val_last]
  ext n
  rw [map_sum,map_zero]
  simp only [P,← Polynomial.coeToPowerSeries.ringHom_apply,map_sum,map_mul,map_pow]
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

end
end BinomialPowerSums.PascalRows
