import BinomialPowerSums.WeightedHarmonicSquare
import BinomialPowerSums.FourthCoefficient

/-! # Bounded harmonic terms in the fourth-order ordinary Apéry limit -/

namespace BinomialPowerSums.Companions

open Finset Filter
open scoped Topology

private theorem harmonicSquare_range (k : ℕ) :
    0 ≤ (harmonicSquare k : ℝ) ∧ (harmonicSquare k : ℝ) ≤ Real.pi^2/6 := by
  constructor
  · simp only [harmonicSquare,Rat.cast_sum,Rat.cast_pow]; positivity
  · apply ge_of_tendsto harmonicSquare_tendsto
    filter_upwards [eventually_ge_atTop k] with n hn
    unfold harmonicSquare
    push_cast
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => sq_nonneg _)

/-- The squared sum of the two inverse-square harmonic numbers has weighted
limit `4 ζ(2)²`. Its first moment tends to its pointwise upper endpoint,
forcing convergence of the second moment there as well. -/
theorem ordinary_weighted_harmonicSquare_sq_tendsto (s : ℕ) :
    Tendsto (fun n => (∑ k ∈ range (n+1), (n.choose k : ℝ)^(s+1) *
      ((harmonicSquare k : ℝ)+(harmonicSquare (n-k) : ℝ))^2) / (ordinary (s+1) n : ℝ))
      atTop (𝓝 (Real.pi^4/9)) := by
  let L := Real.pi^2/3
  let x (n k : ℕ) := (harmonicSquare k : ℝ)+(harmonicSquare (n-k) : ℝ)
  let w (n k : ℕ) := (n.choose k : ℝ)^(s+1)
  let F (n : ℕ) := (ordinary (s+1) n : ℝ)
  have Fpos (n) : 0 < F n := by dsimp [F]; exact_mod_cast ordinary_pos (s+1) n
  have norm (n) : ∑ k ∈ range (n+1), w n k = F n := by simp [F,w,ordinary]
  have bound (n k) : 0 ≤ x n k ∧ x n k ≤ L := by
    dsimp [x,L]
    obtain ⟨a,b⟩ := harmonicSquare_range k
    obtain ⟨a',b'⟩ := harmonicSquare_range (n-k)
    exact ⟨add_nonneg a a',by linarith⟩
  have hl : Tendsto (fun n => (∑ k ∈ range (n+1), w n k*x n k)/F n) atTop (𝓝 L) :=
    ordinary_weighted_harmonicSquare_tendsto s
  have hlow := (tendsto_const_nhds (x := 2*L)).mul hl |>.sub (tendsto_const_nhds (x := L^2))
  have hh : 2*L*L-L^2 = Real.pi^4/9 := by dsimp [L]; ring
  rw [hh] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    change 2*L*((∑ k ∈ range (n+1), w n k*x n k)/F n)-L^2 ≤
      (∑ k ∈ range (n+1), w n k*x n k^2)/F n
    apply (le_div_iff₀ (Fpos n)).mpr
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (Fpos n).ne', ← norm n,
      mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro k _
    have hw : 0 ≤ w n k := by dsimp [w]; positivity
    nlinarith [mul_nonneg hw (sq_nonneg (x n k-L))]
  · intro n
    change (∑ k ∈ range (n+1), w n k*x n k^2)/F n ≤ Real.pi^4/9
    have hL : Real.pi^4/9 = L^2 := by dsimp [L]; ring
    rw [hL, div_le_iff₀ (Fpos n),← norm n,mul_sum]
    apply sum_le_sum
    intro k _
    rw [mul_comm (L^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bound n k).1 (bound n k).2 _) (by dsimp [w]; positivity)

/-- The fourth-power harmonic sums tend to Euler's `ζ(4)`. -/
theorem harmonicFourth_tendsto :
    Tendsto (fun n => (harmonicPower 4 n : ℝ)) atTop (𝓝 (Real.pi^4/90)) := by
  have h := hasSum_zeta_four.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply h.congr
  intro n
  change (∑ i ∈ range (n+1), 1/(i : ℝ)^4) = _
  rw [sum_range_succ' (fun i : ℕ => 1/(i : ℝ)^4) n]
  simp [harmonicPower,reciprocalWeight,one_div]

/-- The sum of the two fourth harmonic numbers has ordinary binomially
weighted limit `2 ζ(4)`. -/
theorem ordinary_weighted_harmonicFourth_tendsto (s : ℕ) :
    Tendsto (fun n => (∑ k ∈ range (n+1), (n.choose k : ℝ)^(s+1) *
      ((harmonicPower 4 k : ℝ)+(harmonicPower 4 (n-k) : ℝ))) / (ordinary (s+1) n : ℝ))
      atTop (𝓝 (Real.pi^4/45)) := by
  let H (k : ℕ) := (harmonicPower 4 k : ℝ)
  have hm : Monotone H := by
    intro i j hij
    dsimp [H,harmonicPower]
    push_cast
    apply sum_le_sum_of_subset_of_nonneg (range_mono hij)
    intro k _ _
    positivity
  have hB (k : ℕ) : 0 ≤ H k ∧ H k ≤ Real.pi^4/90 := by
    refine ⟨?_,ge_of_tendsto harmonicFourth_tendsto (eventually_atTop.2 ⟨k, fun j hj => hm hj⟩)⟩
    dsimp [H,harmonicPower]
    positivity
  have h := ordinary_weighted_tendsto s H _ (by positivity) hB harmonicFourth_tendsto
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
