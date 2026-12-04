import BinomialPowerSums.DifferentialArithmetic
import BinomialPowerSums.EulerSeedTransfer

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

end BinomialPowerSums.DifferentialBound
