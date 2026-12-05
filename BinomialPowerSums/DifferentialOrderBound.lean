import BinomialPowerSums.IndicialEquation
import BinomialPowerSums.PrimeNormDivisibility
import BinomialPowerSums.EulerSeedTransfer
import BinomialPowerSums.EulerEquation
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Differential order from the first new denominator primes

A homogeneous differential equation of order at most w yields an indicial
polynomial of degree at most w. The prime and half-prime windows prescribe
all its factors. Its sole possible nonnegative integral root is zero, so
the original series and its prime-residue seed would be proportional.
-/

namespace BinomialPowerSums.DifferentialBound

open Filter Finset ArithmeticTransfer OrdinaryDigitExpansion Polynomial

theorem positive_order_of_nonzero {μ : ℕ} (u : ℕ → ℚ) (hu : ∃ n,u n ≠ 0)
    (hop : HasOrderAtMost μ (PowerSeries.mk u)) : 0<μ := by
  by_contra! hz
  obtain ⟨m,P,h0,hd,he⟩ := eulerEquation_of_order hop
  let n := Nat.find hu
  have hn : u n ≠ 0 := Nat.find_spec hu
  have hh := he n
  rw [sum_eq_single (0:Fin (m+1))] at hh
  · have hdeg : (P 0).natDegree=0 := by have := hd 0; omega
    have hc := eq_C_of_natDegree_eq_zero hdeg
    have hne : (P 0).coeff 0 ≠ 0 := by
      intro h
      apply h0
      rw [hc,h,C_0]
    simp only [Fin.val_zero,zero_le,if_true,Nat.sub_zero] at hh
    have heval : (P 0).eval (n:ℚ) = (P 0).coeff 0 := by conv_lhs => rw [hc,eval_C]
    exact (mul_ne_zero (heval ▸ hne) hn) hh
  · intro i _ hi
    have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
    split_ifs with hi'
    · rw [not_not.mp (Nat.find_min hu (show n-i.val<n by omega)),mul_zero]
    · rfl
  · simp

private theorem bound_of_factor {μ m w t : ℕ} (u f : ℕ → ℚ) (hf0 : f 0 ≠ 0)
    (hscalar : ¬∃c : ℚ,∀n,u n=c*f n) (ht : t<w)
    (hpre : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n<p,padicNorm p (u n) ≤ (p:ℚ)^t)
    (htrack : ∃κ : ℚ, κ≠0 ∧ ∀b : ℕ, Tracks (fun p ↦ (p:ℚ)^w*u (p+b)) (κ*f b))
    (P : Fin (m+1) → ℚ[X]) (h0 : P 0 ≠ 0) (hdeg : (P 0).natDegree ≤ μ)
    (he : EulerEquation P u) (B : ℚ[X]) (hm : B.Monic) (hd : B.natDegree = w)
    (hb : B ∣ P 0) (hn : ∀ n : ℕ,0<n → B.eval (n:ℚ) ≠ 0) : w<μ := by
  by_contra! hw
  have hh := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hm hb (by omega : (P 0).natDegree ≤ B.natDegree)
  have hpos (n : ℕ) (h : 0<n) : (P 0).eval (n:ℚ) ≠ 0 := by
    calc
      (P 0).eval (n:ℚ) = (P 0).leadingCoeff*B.eval (n:ℚ) := by nth_rw 1 [hh]; simp
      _ ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr h0) (hn n h)
  obtain ⟨κ,hκ,hres⟩ := htrack
  exact hscalar ⟨_,unique_from_constant P u f he (euler_seed_transfer P u f κ hκ ht he hres hpre) hpos hf0⟩

theorem ordinary_order_bound {μ w : ℕ} (u f : ℕ → ℚ) (hw : 0<w) (hf0 : f 0≠0)
    (hscalar : ¬∃c : ℚ,∀n,u n=c*f n) (hwnd : PrimeWindow u id w 0)
    (htrack : ∃κ : ℚ, κ≠0 ∧ ∀b : ℕ, Tracks (fun p ↦ (p:ℚ)^w*u (p+b)) (κ*f b))
    (hop : HasOrderAtMost μ (PowerSeries.mk u)) : w<μ := by
  obtain ⟨m,P,h0,hd,he⟩ := eulerEquation_of_order hop
  apply bound_of_factor u f hf0 hscalar hw (hwnd.mono fun p h hp ↦ (h hp).2) htrack P h0 (hd 0) he
      (X^w) (monic_X.pow _) (by simp)
  · exact X_pow_dvd_of_prime_norm _ w (norm_first_of_window P u id he hwnd)
  · intro n hn
    simp [Nat.ne_of_gt hn]

/-- The prime and half-prime windows force the two coprime indicial factors
before any bound on differential order is imposed. -/
theorem EulerEquation.alternating_window_divisor {m w : ℕ} {u : ℕ → ℚ}
    {P : Fin (m + 1) → ℚ[X]} (he : EulerEquation P u)
    (hpw : PrimeWindow u id 1 (w - 1))
    (hhw : PrimeWindow u (fun p ↦ (p + 1) / 2) (w - 1) 0) :
    X * (X - C (1/2 : ℚ)) ^ (w - 1) ∣ P 0 := by
  have hlin : X ∣ P 0 := by simpa using X_pow_dvd_of_prime_norm _ 1 (norm_first_of_window P u id he hpw)
  have hhalf : (X-C (1/2:ℚ))^(w-1) ∣ P 0 := by
    apply linear_pow_dvd_of_prime_norm _ _ (1/2) _ (by norm_num)
    filter_upwards [norm_first_of_window P u _ he hhw,eventually_gt_atTop 2] with p h hp2 hp
    have hodd := hp.odd_of_ne_two (by omega)
    have hh : (((p+1)/2:ℕ):ℚ)=(1/2:ℚ)*p+1/2 := by
      obtain ⟨a,ha⟩ := hodd
      have hnat : (p+1)/2=a+1 := by omega
      rw [hnat,ha]; push_cast; ring
    simpa only [←hh] using h hp
  have hcop : IsCoprime (X:ℚ[X]) (X-C (1/2:ℚ)) := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub (a:=(0:ℚ)) (b:=1/2) (by norm_num)
  exact hcop.pow_right.mul_dvd hlin hhalf

theorem alternating_order_bound {μ w : ℕ} (u f : ℕ → ℚ) (hw : 0<w) (hf0 : f 0≠0)
    (hscalar : ¬∃c : ℚ,∀n,u n=c*f n) (hpw : PrimeWindow u id 1 (w-1))
    (hhw : PrimeWindow u (fun p ↦ (p+1)/2) (w-1) 0)
    (htrack : ∃κ : ℚ, κ≠0 ∧ ∀b : ℕ, Tracks (fun p ↦ (p:ℚ)^w*u (p+b)) (κ*f b))
    (hop : HasOrderAtMost μ (PowerSeries.mk u)) : w<μ := by
  obtain ⟨m,P,h0,hd,he⟩ := eulerEquation_of_order hop
  let B : ℚ[X] := X*(X-C (1/2:ℚ))^(w-1)
  have hmon : B.Monic := monic_X.mul ((monic_X_sub_C _).pow _)
  have hdeg : B.natDegree=w := by
    simp [B,natDegree_mul (X_ne_zero (R:=ℚ)) (pow_ne_zero _ (X_sub_C_ne_zero _)),show 1+(w-1)=w by omega]
  apply bound_of_factor u f hf0 hscalar (show w-1<w by omega) (hpw.mono fun p h hp ↦ (h hp).2)
    htrack P h0 (hd 0) he B hmon hdeg (he.alternating_window_divisor hpw hhw)
  intro n hn
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  simp only [B,eval_mul,eval_X,eval_pow,eval_sub,eval_C]
  exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ (by linarith))

end BinomialPowerSums.DifferentialBound
