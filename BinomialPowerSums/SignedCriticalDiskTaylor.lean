import BinomialPowerSums.SeedDualSimple

/-!
# A full Taylor basis at a regular point

In Euler form the first d rows vanish and the remaining diagonal
coefficients are nonzero multiples of falling factorials. There are
exactly d free initial values. The equation may have larger order than
the minimal seed equation.
-/

namespace BinomialPowerSums.SeedDual

open FormalLog PowerSeries Finset
open scoped PowerSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] {d : ℕ}

private theorem euler_solution (P : Fin (d+2) → PowerSeries K)
    (y : ℕ → K) (h : RegularSingular.action (eulerRows P) y = 0) :
    (∑ j, P j * (X^j.val * ((derivative K)^[j.val]) (mk y))) = 0 := by
  have hcoeff (k n : ℕ) (u : PowerSeries K) :
      coeff n (X^k * ((derivative K)^[k]) u) =
        (fallingPolynomial k).eval (n:K) * coeff n u := by
    have he := (fallingTheta_coeff k n (u,0)).1
    rw [fallingTheta_taylor] at he
    simpa using he
  ext n
  rw [map_sum,map_zero]
  simp_rw [series_coeff_product (P _),hcoeff,coeff_mk]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,← eulerRows_eval]
  exact congrFun h n

/-- The ordinary point analogue of `simple_zero`, obtained by appending
an identically zero coefficient of the next derivative. -/
theorem regular_taylor [CharZero K] (d : ℕ) (P : Fin (d+1) → PowerSeries K)
    (hp : coeff 0 (P (Fin.last d)) ≠ 0) :
    ∃ y : Fin d → PowerSeries K, LinearIndependent K y ∧
      ∀ i, (∑ j, P j * (derivative K)^[j.val] (y i)) = 0 := by
  let Q : Fin (d+2) → PowerSeries K := Fin.lastCases 0 P
  have hz : Q (Fin.last (d+1)) = X * 0 := by simp [Q]
  have hd (n : ℕ) (hn : d+0 ≤ n) :
      (eulerRows (eulerNormal Q 0) 0).eval (n:K) ≠ 0 := by
    rw [eulerNormal_eval]
    simpa [Q] using mul_ne_zero hp (falling_ge d n hn)
  obtain ⟨y,hy,he⟩ := taylor_solutions_after _ d 0 (initial_rows Q 0) hd
  refine ⟨fun i => mk (y i),?_,fun i => ?_⟩
  · rw [Fintype.linearIndependent_iff] at hy ⊢
    intro c hc
    apply hy c
    funext n
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,map_sum,map_smul,coeff_mk,map_zero]
      using congrArg (coeff n) hc
  · have h := euler_solution _ _ (he i)
    simp_rw [eulerNormal_term Q 0 hz,← mul_sum] at h
    have h' := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero)
    rw [Fin.sum_univ_castSucc] at h'
    simpa only [Q,Fin.lastCases_castSucc,Fin.val_castSucc,Fin.lastCases_last,zero_mul,add_zero]
      using h'

end
end BinomialPowerSums.SeedDual
