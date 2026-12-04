import BinomialPowerSums.HarmonicCoefficient
import BinomialPowerSums.OrdinaryConcentration
import Mathlib.NumberTheory.ZetaValues

/-! # Binomially weighted inverse-square harmonic sums -/

namespace BinomialPowerSums.Companions

open Finset Filter
open scoped Topology

/-- The rational inverse-square harmonic sums tend to the Basel constant. -/
theorem harmonicSquare_tendsto :
    Tendsto (fun n => (harmonicSquare n : ℝ)) atTop (𝓝 (Real.pi^2/6)) := by
  have h := hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply h.congr
  intro n
  change (∑ i ∈ range (n+1), 1/(i : ℝ)^2) = _
  rw [sum_range_succ' (fun i : ℕ => 1/(i : ℝ)^2) n]
  simp [harmonicSquare,reciprocalWeight,one_div]

/-- Binomial power rows transfer the limit of a bounded nonnegative test
sequence when its values approach its upper bound. -/
theorem ordinary_weighted_tendsto (s : ℕ) (u : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hu : ∀ k, 0 ≤ u k ∧ u k ≤ L) (hlim : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => (∑ k ∈ range (n+1), (n.choose k : ℝ)^(s+1)*u k) /
      (ordinary (s+1) n : ℝ)) atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.1 hlim (ε/2) (by linarith)
  obtain ⟨U,hU⟩ := exists_nat_gt (8*L/ε)
  refine ⟨max (4*M) (U+1), ?_⟩
  intro n hn
  let w (k : ℕ) := (n.choose k : ℝ)^(s+1)
  let F : ℝ := ordinary (s+1) n
  let S := ∑ k ∈ range (n+1), w k*u k
  have hF : 0 < F := by dsimp [F]; exact_mod_cast ordinary_pos (s+1) n
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hFsum : ∑ k ∈ range (n+1), w k = F := by simp [F,ordinary,w]
  have hS : S ≤ L*F := by
    rw [← hFsum,mul_sum]
    apply sum_le_sum
    intro k _
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left (hu k).2 (hw k)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hpoint (k : ℕ) : (n : ℝ)^2*(L-u k) ≤ ε/2*n^2 + 4*L*(2*(k : ℝ)-n)^2 := by
    by_cases hk : M ≤ k
    · have hh := hM k hk
      rw [Real.dist_eq, abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hu k).2)] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh.le (sq_nonneg (n:ℝ)), mul_nonneg hL (sq_nonneg (2*(k : ℝ)-n))]
    · have hnk : 4*(k : ℝ) ≤ n := by exact_mod_cast (show 4*k ≤ n by omega)
      have hd : (n : ℝ)^2 ≤ (2*((n : ℝ)-2*k))^2 := pow_le_pow_left₀ hnp.le (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left hd hL, mul_nonneg (sq_nonneg (n : ℝ)) (hu k).1,
        mul_nonneg hε.le (sq_nonneg (n:ℝ))]
  have hvar := ordinary_variance_bound s n
  change (∑ k ∈ range (n+1), (2*(k : ℝ)-n)^2*w k) ≤ n*F at hvar
  have H : (n : ℝ)^2*(L*F-S) ≤ ε/2*n^2*F + 4*L*(n*F) := by
    calc
      _ = ∑ k ∈ range (n+1), ((n : ℝ)^2*L*w k - n^2*(w k*u k)) := by
        rw [sum_sub_distrib,← mul_sum,← mul_sum,hFsum]
        dsimp [S]
        ring
      _ ≤ ∑ k ∈ range (n+1), (ε/2*n^2*w k + 4*L*((2*(k : ℝ)-n)^2*w k)) := by
        apply sum_le_sum
        intro k _
        nlinarith [mul_le_mul_of_nonneg_right (hpoint k) (hw k)]
      _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,hFsum]
      _ ≤ _ := by gcongr
  have hUn : (U : ℝ) ≤ n := by exact_mod_cast (show U ≤ n by omega)
  have hnU := (div_lt_iff₀ hε).mp hU
  have ht : 4*L < ε/2*n := by nlinarith [mul_le_mul_of_nonneg_right hUn hε.le]
  have hh : (n : ℝ)^2*(L*F-S) < n^2*(ε*F) := by
    nlinarith [mul_lt_mul_of_pos_right ht (mul_pos hnp hF)]
  have hlt : L*F-S < ε*F := (mul_lt_mul_iff_right₀ (sq_pos_of_pos hnp)).mp hh
  change dist (S/F) L < ε
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hF).2 hS))]
  have := (div_lt_iff₀ hF).2 (show L*F-S < ε*F from hlt)
  rw [sub_div,mul_div_cancel_right₀ _ hF.ne'] at this
  exact this

/-- The sum of the two endpoint harmonic moments tends to twice `ζ(2)`. -/
theorem ordinary_weighted_harmonicSquare_tendsto (s : ℕ) :
    Tendsto (fun n => (∑ k ∈ range (n+1), (n.choose k : ℝ)^(s+1) *
      ((harmonicSquare k : ℝ)+(harmonicSquare (n-k) : ℝ))) / (ordinary (s+1) n : ℝ))
      atTop (𝓝 (Real.pi^2/3)) := by
  let H (k : ℕ) := (harmonicSquare k : ℝ)
  have hm : Monotone H := by
    intro i j hij
    dsimp [H,harmonicSquare]
    push_cast
    exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => sq_nonneg _)
  have hB (k : ℕ) : 0 ≤ H k ∧ H k ≤ Real.pi^2/6 := by
    refine ⟨?_,ge_of_tendsto harmonicSquare_tendsto (eventually_atTop.2 ⟨k, fun j hj => hm hj⟩)⟩
    dsimp [H,harmonicSquare]
    positivity
  have h := ordinary_weighted_tendsto s H _ (by positivity) hB harmonicSquare_tendsto
  convert h.add h using 1
  · funext n
    let w (k : ℕ) := (n.choose k : ℝ)^(s+1)
    have he : ∑ k ∈ range (n+1), w k*H (n-k) = ∑ k ∈ range (n+1), w k*H k := by
      rw [← sum_range_reflect (fun k => w k*H k) (n+1)]
      apply sum_congr rfl
      intro k hk
      simp [w,Nat.choose_symm (mem_range_succ_iff.mp hk)]
    change (∑ k ∈ range (n+1), w k*(H k+H (n-k)))/_ = _+_
    simp only [mul_add,sum_add_distrib,he,add_div]
    rfl
  · congr 1
    ring

end BinomialPowerSums.Companions
