import BinomialPowerSums.SeedDualSimple

/-! # A double indicial root produces a genuine logarithmic solution -/

namespace BinomialPowerSums.SeedDual

open FormalLog RegularSingular PowerSeries Finset
open scoped PowerSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {d : ℕ}

private theorem correction_initial (q : ℕ → Polynomial ℂ)
    (hs : ∃ m < d, (q 0).derivative.eval (m:ℂ) = 0) :
    ∃ b : Fin d → ℂ, (∃ i, b i ≠ 0) ∧
      ∀ y : ℕ → ℂ, (∀ i : Fin d, y i.val = b i) → ∀ n < d, logCorrection q y n = 0 := by
  classical
  let S := (range d).filter fun n : ℕ => (q 0).derivative.eval (n:ℂ) = 0
  obtain ⟨k,hk,he⟩ := hs
  have hs : S.Nonempty := ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,he⟩⟩
  let m := S.max' hs
  obtain ⟨hm,hz⟩ := mem_filter.mp (S.max'_mem hs)
  have hmd : m < d := mem_range.mp hm
  let D := fun n => (q n).derivative
  let a : Fin (m+1) → ℂ := fun i => if i.val = m then 1 else 0
  let f := solve D (m+1) a 0
  refine ⟨fun i => f i.val,⟨⟨m,hmd⟩,?_⟩,?_⟩
  · change f m ≠ 0
    rw [show f m = a (Fin.last m) from solve_initial D _ a 0 (Fin.last m)]
    simp [a]
  intro y hy n hn
  change action D y n = 0
  rw [action_split]
  have hf (j : ℕ) (hj : j < d) : y j = f j := hy ⟨j,hj⟩
  have hzero (j : ℕ) (hj : j < m) : y j = 0 := by
    rw [hf j (by omega),show f j = a ⟨j,by omega⟩ from solve_initial D _ a 0 ⟨j,by omega⟩]
    exact if_neg (Nat.ne_of_lt hj)
  by_cases h : n ≤ m
  · have hsum : ∀ i : Fin n, y i.val = 0 := fun i => hzero _ (by omega)
    simp only [hsum,mul_zero,sum_const_zero,zero_add]
    by_cases e : n = m
    · rw [e,show (D 0).eval (m:ℂ) = 0 from hz,zero_mul]
    · rw [hzero _ (by omega),mul_zero]
  have hne : (D 0).eval (n:ℂ) ≠ 0 := by
    intro he
    exact h (le_max' S n (mem_filter.mpr ⟨mem_range.mpr hn,he⟩))
  have hsum (i : Fin n) : y i.val = f i.val := hf _ (by omega)
  have hfn : f n = (0 - ∑ i : Fin n, (D (n-i.val)).eval (i.val:ℂ) * f i.val) /
      (D 0).eval (n:ℂ) := by
    unfold f
    rw [solve,dif_neg (by omega)]
    rfl
  simp only [hsum,hf n hn,hfn]
  rw [mul_div_cancel₀ _ hne]
  ring

theorem log_solution (q : ℕ → Polynomial ℂ)
    (hq : ∀ n < d, ∀ i ≤ n, (q (n-i)).eval (i:ℂ) = 0)
    (hd : ∀ n ≥ d, (q 0).eval (n:ℂ) ≠ 0)
    (hs : ∃ m < d, (q 0).derivative.eval (m:ℂ) = 0) :
    ∃ p : Pair ℂ, p.2 ≠ 0 ∧ logAction q (coefficients p) = 0 := by
  obtain ⟨b,⟨i,hi⟩,hb⟩ := correction_initial q hs
  let y := solve q d b 0
  have hy : action q y = 0 := action_solve q d hq hd b _ (fun _ _ => rfl)
  let x := solve q d 0 (-logCorrection q y)
  have hx : action q x = -logCorrection q y :=
    action_solve q d hq hd _ _ (fun n hn => by
      rw [Pi.neg_apply,hb y (solve_initial q d b 0) n hn,neg_zero])
  refine ⟨ofCoefficients (x,y),?_,?_⟩
  · intro h
    have e := congrArg (coeff i.val) (show mk y = 0 from h)
    rw [coeff_mk,show y i.val = b i from solve_initial _ _ _ _ _,map_zero] at e
    exact hi e
  · rw [coefficients_ofCoefficients]
    exact Prod.ext (eq_neg_iff_add_eq_zero.mp hx) hy

theorem log_indicial (P : Fin (d+2) → ℂ⟦X⟧) (u : ℂ⟦X⟧)
    (hu : coeff 0 u ≠ 0) (m : ℕ) (hm : m < d)
    (he : coeff 0 (P (Fin.last d).castSucc) + coeff 0 u * ((m:ℂ)-d) = 0) :
    ∃ p : Pair ℂ, p.2 ≠ 0 ∧
      logAction (eulerRows (eulerNormal P u)) (coefficients p) = 0 := by
  apply log_solution _ (initial_rows P u)
  · intro n hn
    rw [eulerNormal_eval]
    apply mul_ne_zero _ (falling_ge _ _ hn)
    intro h
    have h' : (n:ℂ) = m := sub_left_inj.mp
      (mul_left_cancel₀ hu (add_left_cancel (h.trans he.symm)))
    exact (Nat.ne_of_gt (show n > m by omega)) (Nat.cast_injective h')
  · refine ⟨m,hm,?_⟩
    have hp : eulerRows (eulerNormal P u) 0 =
        (Polynomial.C (coeff 0 (P (Fin.last d).castSucc)) + Polynomial.C (coeff 0 u) *
          (Polynomial.X - Polynomial.C (d:ℂ))) * fallingPolynomial d := by
      apply Polynomial.funext
      intro z
      simp [eulerNormal_eval]
    rw [hp,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      falling_lt _ _ hm,mul_zero,zero_add,Polynomial.eval_mul]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
      Polynomial.eval_X,he,zero_mul]

theorem log_rows {n : ℕ} (Q : Fin n → ℂ⟦X⟧) (p : Pair ℂ)
    (h : logAction (eulerRows Q) (coefficients p) = 0) :
    (∑ i, Q i * (fallingTheta i.val p).1) = 0 ∧
    (∑ i, Q i * (fallingTheta i.val p).2) = 0 := by
  have hd (j : ℕ) (a : ℂ) : (eulerRows Q j).derivative.eval a =
      ∑ i, coeff j (Q i) * (fallingPolynomial i.val).derivative.eval a := by
    simp [eulerRows,Polynomial.derivative_mul,Polynomial.eval_finsetSum]
  constructor
  · ext m
    rw [map_sum,map_zero]
    simp_rw [series_coeff_product,(fallingTheta_coeff _ _ _).1,mul_add,Finset.sum_add_distrib]
    rw [Finset.sum_comm,Finset.sum_comm (s := univ (α := Fin n))]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← eulerRows_eval, ← hd]
    exact congrFun (congrArg Prod.fst h) m
  · ext m
    rw [map_sum,map_zero]
    simp_rw [series_coeff_product,(fallingTheta_coeff _ _ _).2]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc,← Finset.sum_mul,← eulerRows_eval]
    exact congrFun (congrArg Prod.snd h) m

end
end BinomialPowerSums.SeedDual
