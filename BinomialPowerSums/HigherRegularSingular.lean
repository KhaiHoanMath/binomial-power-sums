import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-!
# Formal Taylor solutions of a regular singular equation

For an Euler operator `∑ j, t^j q_j(t d/dt)`, its action on Taylor
coefficients is triangular. If the first `d` rows vanish and the remaining
diagonal entries do not vanish, the first `d` Taylor coefficients determine
a unique solution. The construction here is recursive; no existence of a
solution is assumed.
-/

namespace BinomialPowerSums.RegularSingular

open Finset Polynomial
noncomputable section

variable {K : Type*} [Field K]

/-- Coefficients of the action of an Euler differential operator. -/
def action (q : ℕ → Polynomial K) : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun u n := ∑ k : Fin (n+1), (q (n-k.val)).eval (k.val : K) * u k.val
  map_add' u v := by ext n; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem action_split (q : ℕ → Polynomial K) (u : ℕ → K) (n : ℕ) :
    action q u n =
      (∑ k : Fin n, (q (n-k.val)).eval (k.val : K) * u k.val) +
        (q 0).eval (n : K) * u n := by
  simp [action, Fin.sum_univ_castSucc]

theorem action_reverse (q : ℕ → Polynomial K) (u : ℕ → K) (n : ℕ) :
    action q u n =
      ∑ j : Fin (n+1), (q j.val).eval ((n-j.val : ℕ) : K)*u (n-j.val) := by
  change (∑ k : Fin (n+1), (q (n-k.val)).eval (k.val : K)*u k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => (q (n-k)).eval (k : K)*u k) (n+1),
    Fin.sum_univ_eq_sum_range (fun j => (q j).eval ((n-j : ℕ) : K)*u (n-j)) (n+1),
    ← Finset.sum_range_reflect (fun k => (q (n-k)).eval (k : K)*u k) (n+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp [Nat.sub_sub_self hjn]

/-- A finitely supported Euler operator has the usual finite backward
coefficient formula, including the zero terms before its left endpoint. -/
theorem action_finite (q : ℕ → Polynomial K) (m : ℕ)
    (hq : ∀ j, m ≤ j → q j = 0) (u : ℕ → K) (n : ℕ) :
    action q u n = ∑ j : Fin m,
      if j.val ≤ n then (q j.val).eval ((n-j.val : ℕ) : K)*u (n-j.val) else 0 := by
  rw [action_reverse,
    Fin.sum_univ_eq_sum_range (fun j => (q j).eval ((n-j : ℕ) : K)*u (n-j)) (n+1),
    Fin.sum_univ_eq_sum_range
      (fun j => if j ≤ n then (q j).eval ((n-j : ℕ) : K)*u (n-j) else 0) m]
  let f : ℕ → K := fun j => if j ≤ n then (q j).eval ((n-j : ℕ) : K)*u (n-j) else 0
  have he : (∑ j ∈ Finset.range (n+1), (q j).eval ((n-j : ℕ) : K)*u (n-j)) =
      ∑ j ∈ Finset.range (n+1), f j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
  rw [he]
  change (∑ j ∈ Finset.range (n+1), f j) = ∑ j ∈ Finset.range m, f j
  by_cases hm : m ≤ n+1
  · symm
    apply Finset.sum_subset (Finset.range_mono hm)
    intro j _ hj
    have hjm : m ≤ j := Nat.le_of_not_gt (by simpa using hj)
    simp [f, hq j hjm]
  · apply Finset.sum_subset (Finset.range_mono (Nat.le_of_not_ge hm))
    intro j _ hj
    have hjn : n < j := by simpa using hj
    simp [f, Nat.not_le.mpr hjn]

/-- Recursively solve the triangular coefficient equations with prescribed
initial coefficients. The divisors are separately proved nonzero below. -/
noncomputable def solve (q : ℕ → Polynomial K) (d : ℕ) (a : Fin d → K) (b : ℕ → K) (n : ℕ) : K :=
  if hn : n < d then a ⟨n,hn⟩ else
    (b n - ∑ k : Fin n, (q (n-k.val)).eval (k.val : K) * solve q d a b k.val) /
      (q 0).eval (n : K)
termination_by n

@[simp] theorem solve_initial (q : ℕ → Polynomial K) (d : ℕ) (a : Fin d → K)
    (b : ℕ → K) (n : Fin d) : solve q d a b n.val = a n := by
  rw [solve, dif_pos n.isLt]

/-- A vanishing initial row imposes no constraint on the initial data. -/
theorem action_initial (q : ℕ → Polynomial K) (d : ℕ)
    (hq : ∀ n < d, ∀ k ≤ n, (q (n-k)).eval (k : K) = 0)
    (u : ℕ → K) (n : ℕ) (hn : n < d) : action q u n = 0 := by
  change (∑ k : Fin (n+1), (q (n-k.val)).eval (k.val : K) * u k.val) = 0
  apply Finset.sum_eq_zero
  intro k _
  rw [hq n hn k.val (Nat.le_of_lt_succ k.isLt), zero_mul]

/-- Existence of a Taylor solution for every admissible inhomogeneous term. -/
theorem action_solve (q : ℕ → Polynomial K) (d : ℕ)
    (hq : ∀ n < d, ∀ k ≤ n, (q (n-k)).eval (k : K) = 0)
    (hnz : ∀ n, d ≤ n → (q 0).eval (n : K) ≠ 0)
    (a : Fin d → K) (b : ℕ → K) (hb : ∀ n < d, b n = 0) :
    action q (solve q d a b) = b := by
  ext n
  by_cases hn : n < d
  · rw [action_initial q d hq _ n hn, hb n hn]
  · have hs : solve q d a b n =
        (b n - ∑ k : Fin n, (q (n-k.val)).eval (k.val : K) * solve q d a b k.val) /
          (q 0).eval (n : K) := by rw [solve, dif_neg hn]
    rw [action_split, hs]
    rw [mul_div_cancel₀ _ (hnz n (Nat.le_of_not_gt hn))]
    ring

/-- Uniqueness is obtained coefficient by coefficient, with no convergence
or analytic existence hypothesis. -/
theorem eq_of_initial_of_action (q : ℕ → Polynomial K) (d : ℕ)
    (hnz : ∀ n, d ≤ n → (q 0).eval (n : K) ≠ 0)
    {u v : ℕ → K} (hi : ∀ n < d, u n = v n)
    (he : action q u = action q v) : u = v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · exact hi n hn
    · have hh := congrFun he n
      rw [action_split, action_split] at hh
      have hs : (∑ k : Fin n, (q (n-k.val)).eval (k.val : K) * u k.val) =
          ∑ k : Fin n, (q (n-k.val)).eval (k.val : K) * v k.val := by
        apply Finset.sum_congr rfl
        intro k _
        rw [ih k.val k.isLt]
      rw [hs] at hh
      exact mul_left_cancel₀ (hnz n (Nat.le_of_not_gt hn)) (add_left_cancel hh)

/-- The logarithmic correction is obtained by differentiating the Euler
polynomials, since `q(θ)(v log t)=q(θ)v log t+q'(θ)v`. -/
def logCorrection (q : ℕ → Polynomial K) : (ℕ → K) →ₗ[K] (ℕ → K) :=
  action (fun n => (q n).derivative)

/-- The operator on formal expressions `u+v log t`, represented faithfully
by their two coefficient sequences. -/
def logAction (q : ℕ → Polynomial K) :
    ((ℕ → K) × (ℕ → K)) →ₗ[K] ((ℕ → K) × (ℕ → K)) where
  toFun p := (action q p.1 + logCorrection q p.2, action q p.2)
  map_add' p r := by ext n <;> simp [add_add_add_comm]
  map_smul' c p := by ext n <;> simp [smul_add]

/-- Translation of the formal logarithm by one. -/
def logTranslation : ((ℕ → K) × (ℕ → K)) ≃ₗ[K] ((ℕ → K) × (ℕ → K)) where
  toFun p := (p.1+p.2,p.2)
  invFun p := (p.1-p.2,p.2)
  left_inv p := by ext n <;> simp
  right_inv p := by ext n <;> simp
  map_add' p r := by ext n <;> simp [add_add_add_comm]
  map_smul' c p := by ext n <;> simp [smul_add]

theorem logAction_translation (q : ℕ → Polynomial K) (p : (ℕ → K) × (ℕ → K)) :
    logAction q (logTranslation p) = logTranslation (logAction q p) := by
  ext n <;> simp [logAction, logTranslation, add_comm, add_left_comm]

theorem logTranslation_square_zero (p : (ℕ → K) × (ℕ → K)) :
    logTranslation (logTranslation p - p) - (logTranslation p - p) = 0 := by
  ext n <;> simp [logTranslation]

end
end BinomialPowerSums.RegularSingular
