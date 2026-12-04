import BinomialPowerSums.DominantRoot
import BinomialPowerSums.MomentIdentity

/-! # Characteristic roots from translated moment ratios

If the moments of `X-c` have a nonzero limiting ratio `z`, then testing a
recurrence against high powers of `X-c` detects the value `z+c`. This
allows the two endpoints of the support to be probed independently.
-/

namespace BinomialPowerSums.Moment

open Polynomial Finset Filter Topology
noncomputable section

private abbrev shifted (c : ℂ) : ℂ[X] := X-C c
private abbrev moments (L : ℂ[X] →ₗ[ℂ] ℂ) (c : ℂ) (n : ℕ) := L (shifted c ^ n)

private theorem shifted_ratio_pow (m : ℕ → ℂ) (z : ℂ) (hn : ∀ n, m n ≠ 0)
    (hz : Tendsto (fun n => m (n+1)/m n) atTop (𝓝 z)) (j : ℕ) :
    Tendsto (fun n => m (n+j)/m n) atTop (𝓝 (z^j)) := by
  induction j with
  | zero => simp [hn]
  | succ j ih =>
    rw [pow_succ]
    apply (ih.mul (hz.comp (tendsto_add_atTop_nat j))).congr'
    filter_upwards with n
    change m (n+j)/m n * (m ((n+j)+1)/m (n+j)) = _
    rw [Nat.add_assoc]
    field_simp [hn]

private theorem polynomial_probe (L : ℂ[X] →ₗ[ℂ] ℂ) (c z : ℂ) (hn : ∀ n, moments L c n ≠ 0)
    (hz : Tendsto (fun n => moments L c (n+1)/moments L c n) atTop (𝓝 z)) (P : ℂ[X]) :
    Tendsto (fun n => L (P * shifted c^n)/moments L c n) atTop (𝓝 (P.eval (z+c))) := by
  have h (q : ℂ[X]) :
      Tendsto (fun n => L (q.comp (shifted c) * shifted c^n)/moments L c n) atTop (𝓝 (q.eval z)) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [add_comp,add_mul,map_add,add_div,eval_add] using hp.add hq
    | monomial j a =>
      have hh (n : ℕ) :
          L ((monomial j a).comp (shifted c) * shifted c^n) =
            a * moments L c (n+j) := by
        rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp]
        rw [mul_assoc,← pow_add,Nat.add_comm j n,← smul_eq_C_mul,map_smul,smul_eq_mul]
      simpa only [hh,eval_monomial,mul_div_assoc] using (shifted_ratio_pow _ z hn hz j).const_mul a
  have hh := h (P.comp (X+C c))
  rw [show (P.comp (X+C c)).comp (shifted c) = P by simp [shifted,comp_assoc]] at hh
  simpa only [eval_comp,eval_add,eval_X,eval_C] using hh

private theorem inv_index : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa using h.ofReal

private theorem neighboring_indices : Tendsto (fun n : ℕ => (n:ℂ) / ((n:ℂ)+1)) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1:ℂ)) (f := (atTop : Filter ℕ)) |>.sub
    (inv_index.comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  change 1 - (((n+1:ℕ):ℂ))⁻¹ = _
  push_cast
  field_simp
  ring

private def probe (L : ℂ[X] →ₗ[ℂ] ℂ) (c : ℂ) (W A : ℂ[X]) (e n : ℕ) :=
  L (W * (euler^e) (A*shifted c^n)) / ((n:ℂ)^e * moments L c n)

private theorem euler_succ_shifted (A : ℂ[X]) (c : ℂ) (n : ℕ) :
    euler (A*shifted c^(n+1)) =
      (euler A)*shifted c^(n+1) + ((n+1:ℕ):ℂ) • ((X*A)*shifted c^n) := by
  change X*derivative (A * (X-C c)^(n+1)) = (X*derivative A)*(X-C c)^(n+1) + _
  rw [derivative_mul,derivative_pow]
  simp [shifted,smul_eq_C_mul]
  ring

private theorem probe_step (L : ℂ[X] →ₗ[ℂ] ℂ) (c : ℂ) (W A : ℂ[X]) (e n : ℕ)
    (hm : ∀ n, moments L c n ≠ 0) (hn : n ≠ 0) :
    probe L c W A (e+1) (n+1) =
      probe L c W (euler A) e (n+1) * ((n:ℂ)+1)⁻¹ +
      probe L c W (X*A) e n * ((n:ℂ)/((n:ℂ)+1))^e / (moments L c (n+1)/moments L c n) := by
  simp only [probe,pow_succ (euler : Module.End ℂ ℂ[X]),Module.End.mul_apply,euler_succ_shifted,
    map_add,map_smul,mul_add,mul_smul_comm,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  have h0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [div_pow,pow_succ ((n:ℂ)+1) e]
  field_simp [hm,h0,h1]

private theorem probe_tendsto (L : ℂ[X] →ₗ[ℂ] ℂ) (c z : ℂ) (hz0 : z ≠ 0)
    (hn : ∀ n, moments L c n ≠ 0)
    (hz : Tendsto (fun n => moments L c (n+1)/moments L c n) atTop (𝓝 z)) (W A : ℂ[X]) (e : ℕ) :
    Tendsto (probe L c W A e) atTop (𝓝 ((W*A).eval (z+c) * ((z+c)/z)^e)) := by
  induction e generalizing A with
  | zero =>
    change Tendsto (fun n => probe L c W A 0 n) atTop _
    simpa [probe,mul_assoc] using polynomial_probe L c z hn hz (W*A)
  | succ e ih =>
    have h1 := ((ih (euler A)).comp (tendsto_add_atTop_nat 1)).mul
      (inv_index.comp (tendsto_add_atTop_nat 1))
    have h2 := ((ih (X*A)).mul (neighboring_indices.pow e)).div hz hz0
    have hlim := h1.add h2
    have heq : (W * euler A).eval (z+c) * ((z+c)/z)^e * 0 +
        (W * (X*A)).eval (z+c) * ((z+c)/z)^e * 1^e / z =
        (W*A).eval (z+c) * ((z+c)/z)^(e+1) := by
      simp only [mul_zero,one_pow,mul_one,zero_add,eval_mul,eval_X,pow_succ]
      ring
    rw [heq] at hlim
    apply (tendsto_add_atTop_iff_nat 1).mp (hlim.congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
    simpa only [Function.comp_apply,Pi.div_apply,Nat.cast_add,Nat.cast_one] using (probe_step L c W A e n hn hn'.ne').symm

private theorem normalize_probe (L : ℂ[X] →ₗ[ℂ] ℂ) (c z : ℂ) (hz0 : z ≠ 0)
    (hn : ∀ n, moments L c n ≠ 0)
    (hz : Tendsto (fun n => moments L c (n+1)/moments L c n) atTop (𝓝 z))
    (W A : ℂ[X]) {e D : ℕ} (he : e ≤ D) :
    Tendsto (fun n : ℕ => L (W*(euler^e) (A*shifted c^n))/((n:ℂ)^D*moments L c n))
      atTop (𝓝 ((W*A).eval (z+c) * ((z+c)/z)^e * (0:ℂ)^(D-e))) := by
  apply ((probe_tendsto L c z hz0 hn hz W A e).mul (inv_index.pow (D-e))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hpos
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [show (n:ℂ)^D = (n:ℂ)^e*(n:ℂ)^(D-e) by rw [← pow_add,Nat.add_sub_of_le he]]
  simp [probe,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

private theorem polynomial_euler (L : ℂ[X] →ₗ[ℂ] ℂ) (c z : ℂ) (hz0 : z ≠ 0)
    (hn : ∀ n, moments L c n ≠ 0)
    (hz : Tendsto (fun n => moments L c (n+1)/moments L c n) atTop (𝓝 z))
    (W A P : ℂ[X]) (D : ℕ) (hD : P.natDegree ≤ D) :
    Tendsto (fun n : ℕ => L (W*((aeval euler P) (A*shifted c^n)))/((n:ℂ)^D*moments L c n))
      atTop (𝓝 (P.coeff D * ((W*A).eval (z+c) * ((z+c)/z)^D))) := by
  have hlim := tendsto_finsetSum (range (D+1)) (fun e he =>
    (normalize_probe L c z hz0 hn hz W A (mem_range_succ_iff.mp he)).const_mul (P.coeff e))
  have hsum : (∑ e ∈ range (D+1), P.coeff e *
      ((W*A).eval (z+c) * ((z+c)/z)^e * (0:ℂ)^(D-e))) =
      P.coeff D * ((W*A).eval (z+c) * ((z+c)/z)^D) := by
    rw [sum_eq_single D]
    · simp
    · intro e he hne
      have : 0 < D-e := by have := mem_range_succ_iff.mp he; omega
      simp [zero_pow this.ne']
    · simp
  rw [hsum] at hlim
  apply hlim.congr'
  filter_upwards with n
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < D+1 by omega)]
  simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X,LinearMap.sum_apply,Module.End.mul_apply,
    Module.algebraMap_end_apply,mul_sum,mul_smul_comm,map_smul,smul_eq_mul,sum_div,mul_div_assoc]

/-- The top column of every moment recurrence vanishes at a translated
moment endpoint, provided this endpoint and its translated value are nonzero. -/
theorem leadingColumn_root_of_translated_moments (L : ℂ[X] →ₗ[ℂ] ℂ) (c z : ℂ)
    (hz0 : z ≠ 0) (hc : z+c ≠ 0) (hn : ∀ n, L ((X-C c)^n) ≠ 0)
    (hz : Tendsto (fun n : ℕ => L ((X-C c)^(n+1))/L ((X-C c)^n)) atTop (𝓝 z))
    {M D N : ℕ} (p : Fin (M+1) → ℂ[X]) (hD : ∀ j, (p j).natDegree ≤ D)
    (hrec : ∀ q : ℂ[X], L (testOperator p (X^N*q)) = 0) :
    (leadingColumn p D).IsRoot (z+c) := by
  have h := tendsto_finsetSum univ (fun j => fun _ =>
    polynomial_euler L c z hz0 hn hz (X^j.val) (X^N) (p j) D (hD j))
  have hzero (n : ℕ) : (∑ j, L (X^j.val*((aeval euler (p j)) (X^N * shifted c^n))) /
      ((n:ℂ)^D * moments L c n)) = 0 := by
    rw [← sum_div, ← map_sum]
    simpa only [testOperator,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      hrec (shifted c^n),zero_div] using congrArg (fun v => v / ((n:ℂ)^D * moments L c n)) (hrec (shifted c^n))
  have he := tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hzero n).symm)))
  have hfactor : (∑ j, (p j).coeff D * ((X^j.val * X^N : ℂ[X]).eval (z+c) * ((z+c)/z)^D)) =
      ((leadingColumn p D).eval (z+c)) * ((z+c)^N * ((z+c)/z)^D) := by
    simp [leadingColumn,eval_finsetSum,sum_mul,mul_assoc]
  rw [hfactor] at he
  exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ (div_ne_zero hc hz0)))

end
end BinomialPowerSums.Moment
