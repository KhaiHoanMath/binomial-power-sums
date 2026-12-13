import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

/-! # A boundary test for nonnegative power series

Suppose `G` has nonnegative coefficients, converges strictly inside a
positive real radius `R`, and diverges immediately outside it. If `P G`
converges beyond `R` for a polynomial `P`, then `P(R) = 0`.

We compare partial sums at a point just beyond the radius. If `P(R)`
were nonzero, cancellation would force a fixed proportion of every
large partial sum to lie in its final block. Iteration would contradict
convergence at a point just inside the radius.
-/

namespace BinomialPowerSums.LucasRelations

open Filter Topology Finset PowerSeries
open scoped PowerSeries Polynomial

noncomputable section

/-- Absolute convergence at a real argument. -/
def Converges (F : ℝ⟦X⟧) (x : ℝ) : Prop := Summable (fun n ↦ coeff n F * x^n)

private def part (F : ℝ⟦X⟧) (x : ℝ) (N : ℕ) :=
  ∑ n ∈ range N, coeff n F * x^n

private theorem part_mul (P : ℝ[X]) {M : ℕ} (hM : P.natDegree < M)
    (F : ℝ⟦X⟧) (x : ℝ) (N : ℕ) :
    part ((P : ℝ⟦X⟧) * F) x (N+M) =
      ∑ i ∈ range M, P.coeff i * x^i * part F x (N+(M-i)) := by
  unfold part
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hM]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_mul]
  simp only [map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [show N+M = i+(N+(M-i)) by omega, sum_range_add]
  have hzero : ∑ j ∈ range i, coeff j
      ((Polynomial.coeToPowerSeries.ringHom (Polynomial.C (P.coeff i) * Polynomial.X^i)) * F) *
      x^j = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,coeff_C_mul,coeff_X_pow_mul',
      if_neg (not_le.mpr (mem_range.mp hj)),mul_zero,zero_mul]
  rw [hzero,zero_add,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,coeff_C_mul,Nat.add_comm i j,
    coeff_X_pow_mul,pow_add]
  ring

private def mass (P : ℝ[X]) (M : ℕ) (x : ℝ) := ∑ i ∈ range M, |P.coeff i * x^i|

private theorem part_mono {F : ℝ⟦X⟧} (hf : ∀ n, 0 ≤ coeff n F) {x : ℝ} (hx : 0 ≤ x) :
    Monotone (part F x) :=
  fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun i _ _ ↦ mul_nonneg (hf i) (pow_nonneg hx i))

private theorem part_estimate (P : ℝ[X]) {M : ℕ} (hM : P.natDegree < M)
    {F : ℝ⟦X⟧} (hf : ∀ n, 0 ≤ coeff n F) {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    |P.eval x| * part F x (N+M) ≤ |part ((P : ℝ⟦X⟧) * F) x (N+M)| +
      mass P M x * (part F x (N+M) - part F x N) := by
  have hm := part_mono hf hx
  have hn : 0 ≤ part F x (N+M) := sum_nonneg fun i _ ↦ mul_nonneg (hf i) (pow_nonneg hx _)
  have ha (u v : ℝ) : |u| ≤ |v| + |u-v| := by
    simpa using abs_add_le v (u-v)
  conv_lhs => rw [← abs_of_nonneg hn,← abs_mul]
  refine le_trans (ha _ _) (add_le_add le_rfl ?_)
  have he : P.eval x = ∑ i ∈ range M, P.coeff i * x^i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hM]
    simp [Polynomial.eval_finsetSum]
  rw [he,sum_mul,part_mul P hM,← sum_sub_distrib,mass,sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i hi ↦ ?_
  have h₁ : N ≤ N+(M-i) := by omega
  have h₂ : N+(M-i) ≤ N+M := by omega
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hm h₂))]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hm h₁) _) (abs_nonneg _)

private theorem part_weighted_limit {F : ℝ⟦X⟧} (hf : ∀ n, 0 ≤ coeff n F)
    {z x q : ℝ} (hz : 0 < z) (hx : z < x) (hq : 0 < q) (hl : q*x < z)
    (hs : Converges F z) : Tendsto (fun n ↦ q^n * part F x n) atTop (𝓝 0) := by
  have hx' := hz.trans hx
  let C := ∑' i, coeff i F * z^i
  have h₁ : q * (x/z) < 1 := by rw [← mul_div_assoc,div_lt_one hz]; exact hl
  have h₂ : 1 ≤ x/z := (one_le_div hz).mpr hx.le
  have hu : Tendsto (fun n : ℕ ↦ (q*(x/z))^n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h₁).mul_const C
  apply squeeze_zero _ _ hu
  · intro n
    exact mul_nonneg (pow_nonneg hq.le _)
      (sum_nonneg fun i _ ↦ mul_nonneg (hf i) (pow_nonneg hx'.le _))
  intro n
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
  have h₃ : part F z n ≤ C :=
    Summable.sum_le_tsum _ (fun i _ ↦ mul_nonneg (hf i) (pow_nonneg hz.le _)) hs
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (x/z)^n))
  rw [part,part,mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    _ = (x/z)^i * (coeff i F * z^i) := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h₂ (mem_range.mp hi).le) (mul_nonneg (hf i) (pow_nonneg hz.le _))

private theorem incompatible_growth (S : ℕ → ℝ) {M : ℕ} (hM : 0 < M)
    (hS : Monotone S) (hdiv : Tendsto S atTop atTop)
    {q : ℝ} (hq : 0 < q) (hlim : Tendsto (fun n ↦ q^n * S n) atTop (𝓝 0))
    {A B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : ∀ n, A * S (n+M) ≤ C + B * (S (n+M) - S n))
    (hg : B * (1-q^M) < A) : False := by
  let δ := A - B * (1-q^M)
  have hd : 0 < δ := sub_pos.mpr hg
  obtain ⟨N,hN⟩ := (hdiv.eventually (eventually_gt_atTop (C/δ))).exists
  have hp : 0 < S N := (div_nonneg hc hd.le).trans_lt hN
  have hstep (n : ℕ) (hn : N ≤ n) : q^n * S n < q^(n+M) * S (n+M) := by
    have h₁ : C < S (n+M)*δ :=
      (div_lt_iff₀ hd).mp (hN.trans_le (hS (by omega)))
    have h₂ : B * S n < B * (q^M * S (n+M)) := by
      unfold δ at h₁
      linarith only [h₁,he n]
    rw [pow_add,mul_assoc]
    exact mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left h₂ hb) (pow_pos hq _)
  have hiter (k : ℕ) : q^N * S N ≤ q^(N+k*M) * S (N+k*M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (hstep _ (by omega)).le
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (mul_pos (pow_pos hq N) hp))
  have hLM : L ≤ L*M := Nat.le_mul_of_pos_right L hM
  exact (hL (N+L*M) (by omega)).not_ge (hiter L)

private theorem part_bound {F : ℝ⟦X⟧} {x : ℝ} (h : Converges F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |part F x n| ≤ C := by
  have hs : Summable (fun n ↦ |coeff n F * x^n|) := Summable.abs h
  refine ⟨∑' i, |coeff i F * x^i|,tsum_nonneg (fun _ ↦ abs_nonneg _),fun n ↦ ?_⟩
  exact (abs_sum_le_sum_abs _ _).trans (hs.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _))

/-- The positive boundary of convergence forces a zero in any polynomial
multiplier that increases the real radius. Only a one-sided interval
of convergence of the product is required. -/
theorem polynomial_boundary_zero {F : ℝ⟦X⟧} (hf : ∀ n, 0 ≤ coeff n F)
    {R : ℝ} (hr : 0 < R) (hin : ∀ z, 0 < z → z < R → Converges F z)
    (hout : ∀ x, R < x → ¬ Converges F x) (P : ℝ[X])
    {U : ℝ} (hu : R < U) (hs : ∀ x, R < x → x < U → Converges ((P : ℝ⟦X⟧) * F) x) :
    P.eval R = 0 := by
  by_contra hn
  let M := P.natDegree+1
  let gap (t : ℝ) :=
    |P.eval (R+t)| - mass P M (R+t) * (1-((R-2*t)/(R+t))^M)
  have hgap : 0 < gap 0 := by
    simpa [gap,div_self hr.ne',M] using abs_pos.mpr hn
  have hct : ContinuousAt gap 0 := by
    unfold gap mass
    fun_prop (disch := norm_num; exact hr.ne')
  have hex : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < R/2 ∧ t < U-R ∧ 0 < gap t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : 0 < R/2)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : 0 < U-R)),
      (hct.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hgap]
      with t ht h₁ h₂ h₃
    exact ⟨ht,h₁,h₂,h₃⟩
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := hex.exists
  let x := R+t
  let z := R-t
  let q := (R-2*t)/x
  have hx : R < x := by unfold x; linarith
  have hx' := hr.trans hx
  have hz : 0 < z := by unfold z; linarith
  have hz' : z < R := by unfold z; linarith
  have hq : 0 < q := div_pos (by linarith) hx'
  have hqx : q*x < z := by unfold q z; rw [div_mul_cancel₀ _ hx'.ne']; linarith
  have hdiv : Tendsto (part F x) atTop atTop := by
    have hh := summable_iff_not_tendsto_nat_atTop_of_nonneg
      (f := fun n ↦ coeff n F * x^n) (fun n ↦ mul_nonneg (hf n) (pow_nonneg hx'.le _))
    exact not_not.mp (mt hh.mpr (hout x hx))
  obtain ⟨C,hc,hb⟩ := part_bound (hs x hx (by unfold x; linarith))
  refine incompatible_growth (part F x) (show 0 < M from Nat.succ_pos _)
    (part_mono hf hx'.le) hdiv hq (part_weighted_limit hf hz (hz'.trans hx) hq hqx
      (hin z hz hz')) (B := mass P M x) (A := |P.eval x|) (sum_nonneg fun _ _ ↦ abs_nonneg _)
    hc (fun n ↦ (part_estimate P (show P.natDegree < M from Nat.lt_succ_self _) hf hx'.le n).trans
      (add_le_add (hb _) le_rfl)) (sub_pos.mp h₃)

end
end BinomialPowerSums.LucasRelations
