import BinomialPowerSums.DifferentialArithmetic
import BinomialPowerSums.EulerSeedTransfer
import BinomialPowerSums.DifferentialOrderBound

/-! # An integral indicial root from the first differing coefficient

If two Taylor series satisfy the same normalized Euler equation, the order
of vanishing of any nonzero linear combination is an indicial root. For the
binomial sums this supplies a factor in addition to those forced by primes.
-/

namespace BinomialPowerSums.DifferentialBound

open Companions Filter Finset Polynomial

/-- If two solutions agree up to a scalar below index `h` and differ at
`h`, the first coefficient polynomial vanishes at `h`. -/
theorem EulerEquation.isRoot_of_first_difference {m h : ℕ}
    {P : Fin (m + 1) → ℚ[X]} {u f : ℕ → ℚ} {c : ℚ}
    (hu : EulerEquation P u) (hf : EulerEquation P f)
    (hprev : ∀ n < h, u n = c * f n) (hdiff : u h ≠ c * f h) :
    (P 0).IsRoot (h : ℚ) := by
  let term (v : ℕ → ℚ) (i : Fin (m + 1)) :=
    if i.val ≤ h then (P i).eval (h : ℚ) * v (h - i.val) else 0
  have hsum : ∑ i, (term u i - c * term f i) = 0 := by
    rw [sum_sub_distrib, ← mul_sum]
    change (∑ i, term u i) - c * ∑ i, term f i = 0
    rw [show ∑ i, term u i = 0 from hu h, show ∑ i, term f i = 0 from hf h]
    simp
  rw [sum_eq_single (0 : Fin (m + 1))] at hsum
  · simp only [term, Fin.val_zero, zero_le, if_true, Nat.sub_zero] at hsum
    change (P 0).eval (h : ℚ) = 0
    exact (mul_eq_zero.mp (show (P 0).eval (h : ℚ) * (u h - c * f h) = 0 by
      linear_combination hsum)).resolve_right (sub_ne_zero.mpr hdiff)
  · intro i _ hi
    have hip : 0 < i.val := Nat.pos_of_ne_zero (fun hz ↦ hi (Fin.ext hz))
    by_cases hir : i.val ≤ h
    · simp only [term, if_pos hir, hprev (h - i.val) (by omega)]
      ring
    · simp [term, hir]
  · simp

/-- Any established divisor of the indicial polynomial acquires the extra
factor `X - h` when that divisor is nonzero at the first difference. -/
theorem EulerEquation.mul_first_difference_dvd {m h : ℕ}
    {P : Fin (m + 1) → ℚ[X]} {u f : ℕ → ℚ} {c : ℚ}
    (hu : EulerEquation P u) (hf : EulerEquation P f)
    (hprev : ∀ n < h, u n = c * f n) (hdiff : u h ≠ c * f h)
    {B : ℚ[X]} (hB : B ∣ P 0) (hBh : B.eval (h : ℚ) ≠ 0) :
    B * (X - C (h : ℚ)) ∣ P 0 := by
  obtain ⟨A, hA⟩ := hB
  have hr := hu.isRoot_of_first_difference hf hprev hdiff
  change (P 0).eval (h : ℚ) = 0 at hr
  rw [hA, eval_mul] at hr
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp hr).resolve_left hBh)
  exact ⟨Q, by rw [hA, hQ, mul_assoc]⟩

/-- For an ordinary companion combination of positive top index, every
normalized coefficient equation also holds for the original sum at all rows. -/
theorem EulerEquation.ordinary_seed {m s J : ℕ} {P : Fin (m + 1) → ℚ[X]}
    {c u : ℕ → ℚ} (hu : EulerEquation P u) (hJ : 0 < J) (hc : c J ≠ 0)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J + 1), c j * ordinaryCompanion (s + 1) j n) :
    EulerEquation P (fun n ↦ (ordinary (s + 1) n : ℚ)) := by
  obtain ⟨κ, hκ, hres⟩ := ordinary_shifted_tracks s J c hc u he
  have hw := ordinary_prime_window s J hJ c hc u he
  exact euler_seed_transfer P _ _ κ hκ (show 0 < 2 * J by omega) hu hres
    (hw.mono fun _ hp pp ↦ (hp pp).2)

/-- The alternating shifted-prime congruence transfers every normalized
coefficient equation to the alternating seed, including the initial rows. -/
theorem EulerEquation.alternating_seed {m s J : ℕ} {P : Fin (m + 1) → ℚ[X]}
    {c u : ℕ → ℚ} (hu : EulerEquation P u) (hJ : 0 < J) (hs : 2 * J < s)
    (hc : c J ≠ 0)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J + 1), c j * alternatingCompanion (s + 1) j n) :
    EulerEquation P (fun n ↦ (alternating (s + 1) n : ℚ)) := by
  obtain ⟨κ, hκ, hres⟩ := alternating_shifted_tracks s J hs c hc u he
  have hw := (alternating_prime_windows s J hJ hs c hc u he).1
  exact euler_seed_transfer P _ _ κ hκ (show 2 * J - 1 < 2 * J by omega) hu hres
    (hw.mono fun _ hp pp ↦ (hp pp).2)

/-- Proposition 9.2 for the ordinary sum. Here h is the first coefficient
where the representative differs from its multiple of the original sum. -/
theorem EulerEquation.ordinary_indicial_divisor {m s J h : ℕ} {P : Fin (m + 1) → ℚ[X]}
    {c u : ℕ → ℚ} (hu : EulerEquation P u) (hJ : 0 < J) (hc : c J ≠ 0)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J + 1), c j * ordinaryCompanion (s + 1) j n)
    (hh : 0 < h) (hprev : ∀ n < h, u n = u 0 * (ordinary (s + 1) n : ℚ))
    (hdiff : u h ≠ u 0 * (ordinary (s + 1) h : ℚ)) :
    X ^ (2 * J) * (X - C (h : ℚ)) ∣ P 0 := by
  have hw := ordinary_prime_window s J hJ c hc u he
  apply hu.mul_first_difference_dvd (hu.ordinary_seed hJ hc he) hprev hdiff
  · exact OrdinaryDigitExpansion.X_pow_dvd_of_prime_norm _ _
      (norm_first_of_window P u id hu hw)
  · simp [hh.ne']

/-- Proposition 9.2 for the alternating sum, with the full multiplicity at
one half and the further integral root h. -/
theorem EulerEquation.alternating_indicial_divisor {m s J h : ℕ} {P : Fin (m + 1) → ℚ[X]}
    {c u : ℕ → ℚ} (hu : EulerEquation P u) (hJ : 0 < J) (hs : 2 * J < s)
    (hc : c J ≠ 0)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J + 1), c j * alternatingCompanion (s + 1) j n)
    (hh : 0 < h) (hprev : ∀ n < h, u n = u 0 * (alternating (s + 1) n : ℚ))
    (hdiff : u h ≠ u 0 * (alternating (s + 1) h : ℚ)) :
    (X * (X - C (1/2 : ℚ)) ^ (2 * J - 1)) * (X - C (h : ℚ)) ∣ P 0 := by
  obtain ⟨hp, hhalf⟩ := alternating_prime_windows s J hJ hs c hc u he
  apply hu.mul_first_difference_dvd (hu.alternating_seed hJ hs hc he) hprev hdiff
  · exact hu.alternating_window_divisor hp hhalf
  · have h₁ : (1 : ℚ) ≤ h := by exact_mod_cast hh
    simp only [eval_mul, eval_X, eval_pow, eval_sub, eval_C]
    exact mul_ne_zero (by exact_mod_cast hh.ne') (pow_ne_zero _ (by linarith))

/-- Every positive index can be the first difference, even with the
original germ and its constant coefficient prescribed (Remark 9.3). -/
theorem exists_representative_first_difference (u f : ℕ → ℚ) (hf : f 0 = 1)
    {h : ℕ} (hh : 0 < h) :
    ∃ v : ℕ → ℚ, v =ᶠ[atTop] u ∧ v 0 = u 0 ∧
      (∀ n < h, v n = v 0 * f n) ∧ v h ≠ v 0 * f h := by
  let v (n : ℕ) := if n < h then u 0 * f n else if n = h then u 0 * f h + 1 else u n
  have h₀ : v 0 = u 0 := by simp [v, hh, hf]
  refine ⟨v, ?_, h₀, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop h] with n hn
    have hnh : ¬ n < h := by omega
    simp [v, hnh, hn.ne']
  · intro n hn
    simp [h₀, v, hn]
  · rw [h₀]
    simp [v]

end BinomialPowerSums.DifferentialBound
