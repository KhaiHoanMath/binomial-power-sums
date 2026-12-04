import BinomialPowerSums.AperyConstants

/-! # Strict positivity of the rational Apéry factors

Write `v = x/sin x` and `u = 1 - x cot x`. The Riccati identity
`x u' + u = x² + u²` makes every Taylor coefficient of `u` nonnegative,
and its quadratic coefficient is positive. The equation `x v' = v u`
then proves positivity of every even coefficient of each positive power
of `v` by induction.
-/

namespace BinomialPowerSums.AperyConstants

open PowerSeries Finset

noncomputable section

private abbrev v := sinc⁻¹
private abbrev u : PowerSeries ℚ := 1 - cosine*v

private theorem sinc_mul_v : sinc*v = 1 :=
  PowerSeries.mul_inv_cancel sinc (by simp)

private theorem euler_mul (f g : PowerSeries ℚ) :
    euler (f*g) = euler f*g + f*euler g := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

private theorem euler_cosine : euler cosine = -(X^2)*sinc := by
  ext n
  cases n with
  | zero => rw [coeff_euler]; simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    cases n with
    | zero =>
      simp [coeff_euler, cosine, neg_mul, PowerSeries.coeff_X_pow_mul']
    | succ n =>
      rw [coeff_euler, neg_mul, map_neg, PowerSeries.coeff_X_pow_mul']
      simp only [show 2 ≤ n+1+1 by omega, if_true, show n+1+1-2 = n by omega]
      simp only [cosine, sinc, PowerSeries.coeff_mk, Nat.cast_succ]
      rw [show (n+1+1)%2=n%2 by omega, show (n+1+1)/2=n/2+1 by omega]
      split_ifs
      · rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        have hf : ((n+1).factorial : ℚ) ≠ 0 := by positivity
        have hn : (n : ℚ)+1+1 ≠ 0 := by positivity
        field_simp
        push_cast
        ring
      · ring

private theorem euler_v : euler v = v*u := by
  have hcos := cosine_eq
  unfold euler at hcos
  have h := congrArg (fun f : PowerSeries ℚ => f * v^2) hcos
  have hcancel : sinc*v^2 = v := by rw [sq, ← mul_assoc, sinc_mul_v, one_mul]
  rw [add_mul, hcancel] at h
  simp only [euler, v, PowerSeries.derivative_inv', u]
  linear_combination h

private theorem riccati : euler u + u = X^2 + u^2 := by
  have he : euler u = -(euler cosine*v + cosine*euler v) := by
    dsimp only [u]
    rw [show euler (1 - cosine*v) = -euler (cosine*v) by
      simp [euler]
      ring, euler_mul]
  rw [he, euler_v, euler_cosine]
  have h₁ : -(X^2)*sinc*v = -(X^2 : PowerSeries ℚ) := by rw [mul_assoc, sinc_mul_v, mul_one]
  rw [h₁]
  unfold u
  ring

private theorem u_zero : coeff 0 u = 0 := by
  simp [u,v,coeff_zero_eq_constantCoeff_apply]

private theorem coeff_u_rel (n : ℕ) :
    (n+1:ℚ)*coeff n u =
      (if n=2 then 1 else 0) +
      ∑ k ∈ range (n+1), coeff k u * coeff (n-k) u := by
  have h := congrArg (PowerSeries.coeff n) riccati
  simp only [map_add, coeff_euler, coeff_X_pow, sq u, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  linarith

private theorem coeff_u_nonneg (n : ℕ) : 0 ≤ coeff n u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum : 0 ≤ ∑ k ∈ range (n+1), coeff k u * coeff (n-k) u := by
      apply Finset.sum_nonneg
      intro k hk
      have hk' := mem_range_succ_iff.mp hk
      by_cases h₀ : k=0
      · simp [h₀,u_zero]
      by_cases h₁ : k=n
      · simp [h₁,u_zero]
      exact mul_nonneg (ih k (by omega)) (ih _ (by omega))
    have h := coeff_u_rel n
    have hpos : 0 < (n+1:ℚ) := by positivity
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg hpos hn
    split_ifs at h <;> linarith

private theorem coeff_u_two_pos : 0 < coeff 2 u := by
  have h := coeff_u_rel 2
  have hsum : 0 ≤ ∑ k ∈ range (2+1), coeff k u * coeff (2-k) u :=
    Finset.sum_nonneg fun k _ => mul_nonneg (coeff_u_nonneg _) (coeff_u_nonneg _)
  rw [if_pos rfl] at h
  exact pos_of_mul_pos_right (h.trans_gt (add_pos_of_pos_of_nonneg zero_lt_one hsum)) (by positivity)

private theorem euler_v_pow (s : ℕ) :
    euler (v^(s+1)) = C (s+1:ℚ) * (v^(s+1) * u) := by
  calc
    _ = (s+1:PowerSeries ℚ) * v^s * euler v := by
      simp only [euler, PowerSeries.derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [euler_v]; simp [pow_succ]; ring

private theorem coeff_v_rel (s n : ℕ) :
    (n:ℚ) * coeff n (v^(s+1)) = (s+1:ℚ) *
      ∑ k ∈ range (n+1), coeff k (v^(s+1)) * coeff (n-k) u := by
  have h := congrArg (PowerSeries.coeff n) (euler_v_pow s)
  rw [coeff_euler, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h

/-- Coefficient form of the logarithmic derivative of every power of the
reciprocal sinc series, with the zero coefficient removed from the sum. -/
theorem sinc_inv_pow_recurrence (r d : ℕ) :
    (d+1:ℚ) * coeff (d+1) (sinc⁻¹^r) = (r:ℚ) * ∑ i ∈ range (d+1),
      coeff (d-i) (sinc⁻¹^r) * coeff (i+1) (1-cosine*sinc⁻¹) := by
  cases r with
  | zero => simp [PowerSeries.coeff_one]
  | succ s =>
    have h := coeff_v_rel s (d+1)
    simp only [Nat.cast_succ]
    rw [Nat.cast_succ] at h
    change _ = (s+1:ℚ) * ∑ i ∈ range (d+1), coeff (d-i) (v^(s+1)) * coeff (i+1) u
    rw [h]
    congr 1
    rw [← sum_range_reflect (fun i => coeff i (v^(s+1))*coeff (d+1-i) u) (d+1+1)]
    rw [sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, u_zero, mul_zero, add_zero]
    apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    rw [show d+1-(i+1)=d-i by omega, show d+1-(d-i)=i+1 by omega]

private theorem v_pow_zero (s : ℕ) : coeff 0 (v^(s+1)) = 1 := by
  simp [v, coeff_zero_eq_constantCoeff_apply]

private theorem coeff_v_nonneg (s n : ℕ) : 0 ≤ coeff n (v^(s+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,v_pow_zero]
    have hsum : 0 ≤ ∑ k ∈ range (n+1), coeff k (v^(s+1)) * coeff (n-k) u := by
      apply Finset.sum_nonneg
      intro k hk
      by_cases h : k=n
      · simp [h,u_zero]
      have := mem_range_succ_iff.mp hk
      exact mul_nonneg (ih k (by omega)) (coeff_u_nonneg _)
    have h := coeff_v_rel s n
    exact nonneg_of_mul_nonneg_right (h.trans_ge (mul_nonneg (by positivity) hsum))
      (by exact_mod_cast Nat.pos_of_ne_zero hn)

/-- For all positive exponents every even coefficient of `(x/sin x)^r` is
strictly positive. -/
theorem phi_pos (s j : ℕ) : 0 < phi (s+1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let n := 2*(j+1)
    have hterm : 0 < coeff (2*j) (v^(s+1)) * coeff (n-2*j) u := by
      rw [show n-2*j=2 by dsimp [n]; omega]
      exact mul_pos ih coeff_u_two_pos
    have hsum := Finset.single_le_sum (s := range (n+1))
      (f := fun k => coeff k (v^(s+1)) * coeff (n-k) u)
      (fun k _ => mul_nonneg (coeff_v_nonneg s k) (coeff_u_nonneg _))
      (mem_range.mpr (by dsimp [n]; omega) : 2*j ∈ range (n+1))
    have h := coeff_v_rel s n
    exact pos_of_mul_pos_right (h.trans_gt (mul_pos (by positivity) (hterm.trans_le hsum)))
      (by positivity)

/-- Strict positivity of the alternating factor in every companion degree. -/
theorem beta_pos (s j : ℕ) (hj : 2*j < s+1) : 0 < beta (s+2) j := by
  rw [beta_eq]
  have hh : (0:ℚ) < (s+1:ℚ)-2*j := by
    exact sub_pos.mpr (by exact_mod_cast hj)
  exact mul_pos (div_pos hh (by positivity)) (phi_pos s j)

end

end BinomialPowerSums.AperyConstants
