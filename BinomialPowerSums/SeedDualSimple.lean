import BinomialPowerSums.SeedDualTaylor
import BinomialPowerSums.HigherFormalLog

/-!
# Taylor solutions at a simple zero of the leading coefficient

For an order d + 1 operator with arbitrary Taylor coefficients, a
simple leading zero forces at least d independent Taylor solutions.
The additional indicial root may be an integer and may be resonant.
-/

namespace BinomialPowerSums.SeedDual

open FormalLog PowerSeries Finset
open scoped PowerSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type*} [Field K]

def eulerRows {m : ℕ} (P : Fin m → PowerSeries K) (j : ℕ) :=
  ∑ i, Polynomial.C (coeff j (P i)) * fallingPolynomial i.val

theorem eulerRows_eval {m : ℕ} (P : Fin m → PowerSeries K) (j : ℕ) (a : K) :
    (eulerRows P j).eval a = ∑ i, coeff j (P i) * (fallingPolynomial i.val).eval a := by
  simp [eulerRows,Polynomial.eval_finsetSum]

theorem series_coeff_product (p u : PowerSeries K) (n : ℕ) :
    coeff n (p*u) = ∑ k : Fin (n+1), coeff (n-k.val) p * coeff k.val u := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem coeff_falling (k n : ℕ) (u : PowerSeries K) :
    coeff n (X^k * ((derivative K)^[k]) u) =
      (fallingPolynomial k).eval (n:K) * coeff n u := by
  have he := (fallingTheta_coeff k n (u,0)).1
  rw [fallingTheta_taylor] at he
  simpa using he

private theorem rows_solved {m : ℕ} (P : Fin m → PowerSeries K)
    (y : ℕ → K) (h : RegularSingular.action (eulerRows P) y = 0) :
    (∑ j, P j * (X^j.val * ((derivative K)^[j.val]) (mk y))) = 0 := by
  ext n
  rw [map_sum,map_zero]
  simp_rw [series_coeff_product (P _),coeff_falling,coeff_mk]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,← eulerRows_eval]
  exact congrFun h n

theorem falling_lt (k n : ℕ) (h : n < k) :
    (fallingPolynomial k).eval (n : K) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fallingPolynomial,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C]
    by_cases hn : n = k
    · rw [hn,sub_self,zero_mul]
    · rw [ih (by omega),mul_zero]

theorem falling_ge [CharZero K] (k n : ℕ) (h : k ≤ n) :
    (fallingPolynomial k).eval (n : K) ≠ 0 := by
  induction k with
  | zero => simp [fallingPolynomial]
  | succ k ih =>
    rw [fallingPolynomial,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))) (ih (by omega))

variable {d : ℕ}

def eulerNormal (P : Fin (d+2) → PowerSeries K) (u : PowerSeries K)
    (i : Fin (d+2)) : PowerSeries K :=
  if i.val ≤ d then X^(d-i.val) * P i else u

theorem initial_rows (P : Fin (d+2) → PowerSeries K) (u : PowerSeries K)
    (n : ℕ) (hn : n < d) (k : ℕ) (hk : k ≤ n) :
    (eulerRows (eulerNormal P u) (n-k)).eval (k : K) = 0 := by
  rw [eulerRows_eval]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : k < i.val
  · rw [falling_lt _ _ h,mul_zero]
  rw [eulerNormal,if_pos (by omega),coeff_X_pow_mul',if_neg (by omega),zero_mul]

theorem eulerNormal_eval (P : Fin (d+2) → PowerSeries K) (u : PowerSeries K) (n : K) :
    (eulerRows (eulerNormal P u) 0).eval (n:K) =
      (coeff 0 (P (Fin.last d).castSucc) + coeff 0 u * ((n:K)-d)) *
        (fallingPolynomial d).eval (n:K) := by
  rw [eulerRows_eval,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have hz (j : Fin d) : coeff 0 (eulerNormal P u j.castSucc.castSucc) = 0 := by
    rw [eulerNormal,if_pos (by simp),coeff_X_pow_mul',if_neg (by simp; omega)]
  simp only [hz,zero_mul,sum_const_zero,zero_add]
  simp only [eulerNormal,Fin.val_castSucc,Fin.val_last,
    le_refl,if_true,Nat.sub_self,pow_zero,one_mul,Nat.not_succ_le_self,if_false]
  rw [fallingPolynomial,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C]
  ring

private theorem diagonal_bound [CharZero K] (P : Fin (d+2) → PowerSeries K)
    (u : PowerSeries K) (hu : coeff 0 u ≠ 0) :
    ∃ m : ℕ, ∀ n ≥ d, n ≠ m → (eulerRows (eulerNormal P u) 0).eval (n:K) ≠ 0 := by
  let a := coeff 0 (P (Fin.last d).castSucc)
  by_cases h : ∃ m : ℕ, a + coeff 0 u * ((m:K)-d) = 0
  · obtain ⟨m,hm⟩ := h
    refine ⟨m,fun n hn hne => ?_⟩
    rw [eulerNormal_eval]
    apply mul_ne_zero _ (falling_ge _ _ hn)
    intro hz
    apply hne
    exact Nat.cast_injective (R := K)
      (sub_left_inj.mp (mul_left_cancel₀ hu (add_left_cancel (hz.trans hm.symm))))
  · refine ⟨0,fun n hn _ => ?_⟩
    rw [eulerNormal_eval]
    exact mul_ne_zero (fun he => h ⟨n,he⟩) (falling_ge _ _ hn)

theorem eulerNormal_term (P : Fin (d+2) → PowerSeries K)
    (u : PowerSeries K) (hu : P (Fin.last (d+1)) = X*u) (j : Fin (d+2)) (y : PowerSeries K) :
    eulerNormal P u j * (X^j.val * y) = X^d * (P j * y) := by
  rw [eulerNormal]
  split
  next h =>
    rw [← mul_assoc,mul_right_comm _ (P j),← pow_add,Nat.sub_add_cancel h,mul_assoc]
  next h =>
    have hj : j = Fin.last (d+1) := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hj,hu,Fin.val_last,pow_succ]
    ring

/-- In any characteristic-zero field an order d+1 operator with
a simple leading zero admits d independent Taylor solutions. -/
theorem simple_zero [CharZero K] (d : ℕ) (P : Fin (d+2) → PowerSeries K)
    (h0 : constantCoeff (P (Fin.last (d+1))) = 0)
    (h1 : coeff 1 (P (Fin.last (d+1))) ≠ 0) :
    ∃ y : Fin d → PowerSeries K, LinearIndependent K y ∧
      ∀ i, (∑ j, P j * (derivative K)^[j.val] (y i)) = 0 := by
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr h0
  have hv : coeff 0 u ≠ 0 := by
    rw [hu] at h1
    simpa using h1
  obtain ⟨y,hy,he⟩ := taylor_solutions _ d (initial_rows P u) (diagonal_bound P u hv)
  refine ⟨fun i => mk (y i), ?_,fun i => ?_⟩
  · rw [Fintype.linearIndependent_iff] at hy ⊢
    intro c hc
    apply hy c
    funext n
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,map_sum,map_smul,coeff_mk,map_zero]
      using congrArg (coeff n) hc
  · have h := rows_solved _ _ (he i)
    simp_rw [eulerNormal_term P u hu,← mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero)

end
end BinomialPowerSums.SeedDual
