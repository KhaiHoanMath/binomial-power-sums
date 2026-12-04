import BinomialPowerSums.DifferentialWindows

/-! # Exact transfer of a triangular Euler equation to the integral seed

The terms indexed before the new prime are killed by the excess power of p.
This retains the truncated summation range even in the first rows of the
transferred equation.
-/

namespace BinomialPowerSums.DifferentialBound

open Filter Finset ArithmeticTransfer Polynomial

private theorem tracks_shift_poly (P : ℚ[X]) (b : ℕ) :
    Tracks (fun p : ℕ => P.eval ((p+b:ℕ):ℚ)) (P.eval (b:ℚ)) := by
  have hs : Tracks (fun p : ℕ => ((p+b:ℕ):ℚ)) (b:ℚ) := by
    simpa only [Nat.cast_add,zero_add] using Tracks.prime.add (Tracks.const (b:ℚ))
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [eval_add] using hP.add hQ
  | monomial i a => simpa only [eval_monomial] using (Tracks.const a).mul (hs.pow i)

private theorem preceding_tracks_zero {u : ℕ → ℚ} {w t : ℕ} (ht : t < w)
    (hprev : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n < p, padicNorm p (u n) ≤ (p:ℚ)^t)
    {b i : ℕ} (hi : b < i) :
    Tracks (fun p : ℕ => (p:ℚ)^w*u (p+b-i)) 0 := by
  filter_upwards [hprev,eventually_gt_atTop i] with p hp hpi hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hnorm (k : ℕ) : padicNorm p ((p:ℚ)^k) = ((p:ℚ)^k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,padicNorm.mul,ih,padicNorm.padicNorm_p_of_prime,mul_inv_rev]; ring
  have h1 : 1 < (p:ℚ) := by exact_mod_cast hprime.one_lt
  rw [sub_zero,padicNorm.mul,hnorm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hp hprime (p+b-i) (by omega)) (by positivity))
  rw [←div_eq_inv_mul,div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ h1 ht

/-- Transfer an eventual coefficient recurrence to an Euler equation valid
also at its finite lower boundary, using its residue on every shifted prime. -/
theorem euler_seed_transfer_eventually {m w t : ℕ} (P : Fin (m+1) → ℚ[X]) (u f : ℕ → ℚ)
    (κ : ℚ) (hκ : κ≠0) (ht : t < w)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ i, (if i.val≤n then (P i).eval (n:ℚ)*u (n-i.val) else 0) = 0)
    (hres : ∀ b, Tracks (fun p : ℕ => (p:ℚ)^w*u (p+b)) (κ*f b))
    (hprev : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n < p, padicNorm p (u n) ≤ (p:ℚ)^t) :
    EulerEquation P f := by
  intro b
  let x (i : Fin (m+1)) (p : ℕ) := (P i).eval ((p+b:ℕ):ℚ) * ((p:ℚ)^w * u (p+b-i.val))
  let y (i : Fin (m+1)) : ℚ := if i.val≤b then (P i).eval (b:ℚ)*(κ*f (b-i.val)) else 0
  have hy (i : Fin (m+1)) : Tracks (x i) (y i) := by
    have hP := tracks_shift_poly (P i) b
    by_cases hi : i.val≤b
    · simpa only [x,y,if_pos hi,Nat.add_sub_assoc hi] using hP.mul (hres (b-i.val))
    · simpa only [x,y,if_neg hi,mul_zero] using hP.mul (preceding_tracks_zero ht hprev (lt_of_not_ge hi))
  have hz : ∀ᶠ p : ℕ in atTop, p.Prime → ∑ i, x i p = 0 := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hu
    filter_upwards [eventually_ge_atTop (N+m)] with p hp _
    have h := hN (p+b) (by omega)
    have hidx (i : Fin (m+1)) : i.val≤ p+b := by have := i.isLt; omega
    simp only [if_pos (hidx _)] at h
    calc
      _ = (p:ℚ)^w * ∑ i : Fin (m+1), (P i).eval ((p+b:ℕ):ℚ) * u (p+b-i.val) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm .. 
      _ = 0 := by rw [h,mul_zero]
  have he := (Tracks.sum hy).zero_of_eventually_zero hz
  apply (mul_right_inj' hκ).mp
  rw [mul_zero]
  calc
    _ = ∑ i, y i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp only [y]
      split_ifs <;> ring
    _ = 0 := he

/-- The exact triangular relation of a deformed sequence is also an exact
triangular relation of its integral seed. -/
theorem euler_seed_transfer {m w t : ℕ} (P : Fin (m+1) → ℚ[X]) (u f : ℕ → ℚ)
    (κ : ℚ) (hκ : κ≠0) (ht : t < w) (hu : EulerEquation P u)
    (hres : ∀ b, Tracks (fun p : ℕ => (p:ℚ)^w*u (p+b)) (κ*f b))
    (hprev : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n < p, padicNorm p (u n) ≤ (p:ℚ)^t) :
    EulerEquation P f :=
  euler_seed_transfer_eventually P u f κ hκ ht (Eventually.of_forall hu) hres hprev

end BinomialPowerSums.DifferentialBound
