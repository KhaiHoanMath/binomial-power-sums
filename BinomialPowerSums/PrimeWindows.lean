import BinomialPowerSums.PrimeAsymptotics
import Mathlib.NumberTheory.Primorial

/-! # The two prime ranges in the alternating growth law -/

namespace BinomialPowerSums

open Finset Filter Topology Real Asymptotics

private theorem primorial_valuation (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (primorial n).factorization p = if p ≤ n then 1 else 0 := by
  split_ifs with h
  · exact Nat.factorization_eq_one_of_squarefree (squarefree_primorial n) hp (hp.dvd_primorial_iff.mpr h)
  · exact Nat.factorization_eq_zero_of_not_dvd (hp.dvd_primorial_iff.not.mpr h)

/-- Saving one factor of every prime between `N` and `2N` sharpens the
upper estimate by a quotient of primorials. -/
theorem upper_two_windows {N q D B : ℕ} (hN : 0 < N) (hq : 0 < q)
    (hD : D ≠ 0) (hB : B ≠ 0) (hd : D ∣ B * Nat.lcmUpto (2*N)^q)
    (hhigh : ∀ p, p.Prime → N < p → p ≤ 2*N → D.factorization p ≤ q-1) :
    D * primorial (2*N) ≤ B * Nat.lcmUpto (2*N)^q * primorial N := by
  have hT := mul_ne_zero hB (pow_ne_zero q (Nat.lcmUpto_ne_zero (2*N)))
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hT) (primorial_pos N))
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hD (primorial_ne_zero _))
    (mul_ne_zero hT (primorial_ne_zero _))).mp
  intro p hp
  have hd' := (Nat.factorization_le_iff_dvd hD hT).mpr hd p
  rw [Nat.factorization_mul hD (primorial_ne_zero _), Nat.factorization_mul hT (primorial_ne_zero _)]
  simp only [Finsupp.add_apply, primorial_valuation _ hp]
  by_cases hlo : p ≤ N
  · simp [hlo, show p ≤ 2*N by omega, hd']
  by_cases hhi : p ≤ 2*N
  · have hlog : p.log (2*N) = 1 := Nat.log_eq_one_iff'.mpr ⟨hhi, by nlinarith [hp.two_le]⟩
    have hh := hhigh p hp (by omega) hhi
    simp [hlo, hhi, Nat.factorization_mul hB (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),
      Nat.factorization_pow, Nat.factorization_lcmUpto _ hp, hlog]
    omega
  · simpa [hlo, hhi] using hd'

/-- The lower exponents in the two prime ranges give a primorial lower bound.
All small exceptional primes are absorbed by a constant independent of N. -/
theorem lower_two_windows {N q D K : ℕ} (hq : 0 < q) (hD : D ≠ 0)
    (hlo : ∀ p, p.Prime → K < p → p ≤ N → q ≤ D.factorization p)
    (hhi : ∀ p, p.Prime → K < p → N < p → p ≤ 2*N → q-1 ≤ D.factorization p) :
    primorial N * primorial (2*N)^(q-1) ≤ D * primorial K^q := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hD) (pow_pos (primorial_pos _) _))
  apply (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (primorial_ne_zero _) (pow_ne_zero _ (primorial_ne_zero _)))
    (mul_ne_zero hD (pow_ne_zero _ (primorial_ne_zero _)))).mp
  intro p hp
  simp only [Nat.factorization_mul (primorial_ne_zero _) (pow_ne_zero _ (primorial_ne_zero _)),
    Nat.factorization_mul hD (pow_ne_zero _ (primorial_ne_zero _)), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, primorial_valuation _ hp]
  by_cases h₁ : p ≤ N <;> by_cases h₂ : p ≤ 2*N <;> by_cases h₃ : p ≤ K <;>
    simp [h₁, h₂, h₃] <;> first | omega | have := hlo p hp (by omega) h₁; omega |
      have := hhi p hp (by omega) (by omega) h₂; omega

/-- PNT in its lcm and primorial formulations gives the same normalized limit. -/
theorem primorial_asymptotic_of_lcm
    (hl : Tendsto (fun n : ℕ ↦ Real.log (Nat.lcmUpto n) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ Real.log (primorial n) / n) atTop (𝓝 1) := by
  have hs : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
    apply (isLittleO_iff_tendsto' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx; simp [hx.ne'])).mpr
    simpa [Real.sqrt_div_self, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  have hd := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ha := hl.sub hd
  apply (show Tendsto _ atTop (𝓝 (1:ℝ)) from by simpa using ha).congr'
  filter_upwards with n
  change _ - (Chebyshev.psi n - Chebyshev.theta n)/(n:ℝ) = _
  rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  ring


private theorem tendsto_double_ratio (f : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ f (2*n) / n) atTop (𝓝 2) := by
  have hd : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop b).mono (fun n hn ↦ by omega)
  have ht := (h.comp hd).const_mul (2:ℝ)
  apply (show Tendsto _ atTop (𝓝 (2:ℝ)) from by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  field_simp

/-- A loss of one prime factor in the second window changes the rate from
`2q` to `2q−1`. Fixed factors and the finitely many exceptional primes do
not affect the limit. -/
theorem growth_of_two_windows (D : ℕ → ℕ) (q K B : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hD : ∀ n, 0 < D n)
    (lower : ∀ᶠ n in atTop, primorial n * primorial (2*n)^(q-1) ≤ D n * primorial K^q)
    (upper : ∀ᶠ n in atTop, D n * primorial (2*n) ≤ B*Nat.lcmUpto (2*n)^q * primorial n)
    (hpnt : Tendsto (fun n : ℕ ↦ Real.log (Nat.lcmUpto n) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ Real.log (D n) / n) atTop (𝓝 (2*q-1 : ℝ)) := by
  have hπ := primorial_asymptotic_of_lcm hpnt
  have hl₂ := tendsto_double_ratio _ hpnt
  have hp₂ := tendsto_double_ratio _ hπ
  have hconst (x : ℝ) : Tendsto (fun n : ℕ ↦ x / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo := (hπ.add (hp₂.const_mul ((q:ℝ)-1))).sub (hconst (q*Real.log (primorial K)))
  have hhi := (((hl₂.const_mul (q:ℝ)).add hπ).add (hconst (Real.log B))).sub hp₂
  have hlim₁ : (1 + ((q:ℝ)-1)*2)-0 = 2*q-1 := by ring
  have hlim₂ : ((q:ℝ)*2+1+0)-2 = 2*q-1 := by ring
  rw [hlim₁] at hlo
  rw [hlim₂] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [lower, eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hm' := primorial_pos (2*n)
    have hd' := hD n
    have he : Real.log ((primorial n : ℝ)*(primorial (2*n) : ℝ)^(q-1)) ≤
        Real.log ((D n:ℝ)*(primorial K:ℝ)^q) := by
      apply Real.log_le_log (mul_pos (by exact_mod_cast primorial_pos n) (by positivity))
      exact_mod_cast hn
    rw [Real.log_mul (by exact_mod_cast primorial_ne_zero n) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast primorial_ne_zero K)),
      Real.log_pow, Nat.cast_sub hq, Nat.cast_one] at he
    simp only [← mul_div_assoc, ← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · filter_upwards [upper, eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hp' := primorial_pos (2*n)
    have hl' := Nat.lcmUpto_pos (2*n)
    have hd' := hD n
    have he : Real.log ((D n : ℝ)*(primorial (2*n) : ℝ)) ≤
        Real.log (((B : ℝ)*(Nat.lcmUpto (2*n) : ℝ)^q)*(primorial n : ℝ)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hn
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by exact_mod_cast primorial_ne_zero n), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at he
    simp only [← mul_div_assoc, ← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith

end BinomialPowerSums
