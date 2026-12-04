import BinomialPowerSums.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Rational solution germs for the exponent-two recurrences -/

namespace BinomialPowerSums

open Filter Topology

variable {K : Type*} [Field K] [CharZero K]

/-- `v` solves the first-order central binomial recurrence on the indicated tail. -/
def CentralSolutionFrom (N : ℕ) (v : ℕ → K) : Prop :=
  ∀ n ≥ N, ((n : K)+1) * v (n+1) = 2*(2*(n : K)+1) * v n

private theorem central_step_cast (n : ℕ) :
    ((n : K)+1) * ((n+1).centralBinom : K) = 2*(2*(n : K)+1) * (n.centralBinom : K) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

/-- All eventual solutions for `r = 2` are scalar multiples of the original sum.
The scalar can already be read at the first index of any valid tail. -/
theorem centralSolutionFrom_iff (N : ℕ) (v : ℕ → K) :
    CentralSolutionFrom N v ↔ ∃! c : K, ∀ n ≥ N, v n = c * (n.centralBinom : K) := by
  constructor
  · intro h
    have hN : (N.centralBinom : K) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero N
    let c : K := v N / N.centralBinom
    have hbase : v N = c * (N.centralBinom : K) := (div_mul_cancel₀ _ hN).symm
    refine ⟨c, ?_, ?_⟩
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction k with
      | zero => simpa using hbase
      | succ k ih =>
        have hn' : ((N+k : ℕ) : K)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (N+k))
        apply mul_left_cancel₀ hn'
        calc
          _ = 2*(2*((N+k : ℕ) : K)+1) * v (N+k) := h (N+k) (by omega)
          _ = c * (2*(2*((N+k : ℕ) : K)+1) * ((N+k).centralBinom : K)) := by rw [ih (by omega)]; ring
          _ = _ := by
            rw [← central_step_cast (K := K) (N+k)]
            exact mul_left_comm _ _ _
    · intro d hd
      exact mul_right_cancel₀ hN ((hd N le_rfl).symm.trans hbase)
  · rintro ⟨c, hc, _⟩ n hn
    rw [hc n hn, hc (n+1) (by omega)]
    linear_combination c * central_step_cast (K := K) n

/-- The Apéry ratio of a rational solution of the exponent-two recurrence is
constant on its tail. Its denominators all divide the denominator of that constant. -/
theorem central_rational_solution (N : ℕ) (v : ℕ → ℚ) (hv : CentralSolutionFrom N v) :
    ∃ c : ℚ, (∀ n ≥ N, v n = c * (n.centralBinom : ℚ)) ∧
      Tendsto (fun n => (v n : ℝ) / (n.centralBinom : ℝ)) atTop (𝓝 (c : ℝ)) ∧
      ∀ n ≥ N, (v n).den ∣ c.den := by
  obtain ⟨c, hc, _⟩ := (centralSolutionFrom_iff N v).mp hv
  refine ⟨c, hc, ?_, ?_⟩
  · apply Filter.Tendsto.congr' _ tendsto_const_nhds
    apply Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hz : (n.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero n
    change (c : ℝ) = (v n : ℝ) / (n.centralBinom : ℝ)
    rw [hc n hn, Rat.cast_mul, Rat.cast_natCast, mul_div_cancel_right₀ _ hz]
  · intro n hn
    rw [hc n hn]
    simpa using Rat.mul_den_dvd c (n.centralBinom : ℚ)

end BinomialPowerSums
