import BinomialPowerSums.ArithmeticTransfer
import BinomialPowerSums.Lucas
import BinomialPowerSums.LowOrders
import BinomialPowerSums.OrdinaryCubes

/-!
# Excluding first-order recurrences for odd ordinary powers

At `n = p*a + p-1` the two adjacent terms of an ordinary sum of odd powers
reduce to `F(a)` and `F(a+1)`, whereas `n` reduces to `-1`. Consequently a
first-order relation has a constant-coefficient specialization at `-1` valid
for every `a`. The first two rows force both coefficients to vanish. Dividing
out `X+1` and descending on degree rules out the relation entirely.
-/

namespace BinomialPowerSums

open Finset Filter Polynomial ArithmeticTransfer

/-- Integer congruences give the rational prime-tracking relation. -/
theorem tracks_of_residues (x : ℕ → ℤ) (y : ℤ)
    (h : ∀ᶠ p in atTop, p.Prime → (x p : ZMod p) = (y : ZMod p)) :
    Tracks (fun p => (x p : ℚ)) (y : ℚ) := by
  filter_upwards [h] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  rw [← Int.cast_sub, padicNorm.int_lt_one_iff]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub, hp hprime, sub_self]

/-- Specialize complex polynomial relations at rational prime residues. -/
theorem transfer_samples {ι : Type*} [Fintype ι] (P : ι → ℂ[X])
    {t : ℕ → ℚ} {s : ℚ} {v : ι → ℕ → ℚ} {w : ι → ℚ}
    (ht : Tracks t s) (hv : ∀ i, Tracks (v i) (w i))
    (hz : ∀ᶠ p in atTop, p.Prime → ∑ i, (P i).eval (t p : ℂ) * (v i p : ℂ) = 0) :
    ∑ i, (P i).eval (s : ℂ) * (w i : ℂ) = 0 := by
  classical
  let J := (i : ι) × (P i).support
  let A (j : J) := (P j.1).coeff j.2.val
  have expand (a : ℚ) (b : ι → ℚ) :
      (∑ j : J, (a^j.2.val * b j.1) • A j) = ∑ i, (P i).eval (a : ℂ) * (b i : ℂ) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    trans ∑ j : (P i).support, ((P i).coeff j.val * (a : ℂ)^j.val) * (b i : ℂ)
    · apply Finset.sum_congr rfl
      intro j _
      simp [A, Algebra.smul_def]
      ring
    · exact Finset.sum_coe_sort (P i).support (fun k : ℕ => (P i).coeff k * (a : ℂ)^k * (b i : ℂ))
  rw [← expand]
  apply transfer_linear_relation A (x := fun j p => (t p)^j.2.val * v j.1 p)
  · intro j
    exact (ht.pow _).mul (hv j.1)
  · filter_upwards [hz] with p hp hprime
    exact (expand (t p) (fun i => v i p)).trans (hp hprime)

private theorem specialize_first_order {r : ℕ} (hr : Odd r) (P Q : ℂ[X]) {N : ℕ}
    (h : ∀ n ≥ N, P.eval (n : ℂ) * (ordinary r n : ℂ) +
        Q.eval (n : ℂ) * (ordinary r (n+1) : ℂ) = 0) (a : ℕ) :
    P.eval (-1) * (ordinary r a : ℂ) + Q.eval (-1) * (ordinary r (a+1) : ℂ) = 0 := by
  let n (p : ℕ) := p*a+(p-1)
  have hr' : 0 < r := by obtain ⟨b,hb⟩ := hr; omega
  have index (p : ℕ) (hp : p.Prime) : ((n p : ℕ) : ZMod p) = -1 := by
    simp [n, Nat.cast_sub hp.pos]
  have tn : Tracks (fun p => (n p : ℚ)) (-1) := by
    simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_one] using
      (tracks_of_residues (fun p => (n p : ℤ)) (-1) (by
        filter_upwards [] with p hp
        simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_one] using index p hp))
  have left : Tracks (fun p => (ordinary r (n p) : ℚ)) (ordinary r a : ℚ) := by
    apply tracks_of_residues (fun p => (ordinary r (n p) : ℤ)) (ordinary r a : ℤ)
    filter_upwards [eventually_gt_atTop 2] with p h2 hp
    simp only [Int.cast_natCast, n]
    rw [ordinary_lucas hp hr' a (p-1) (by omega), ordinary_pred_prime_odd hp (by omega) hr, mul_one]
  have right : Tracks (fun p => (ordinary r (n p+1) : ℚ)) (ordinary r (a+1) : ℚ) := by
    apply tracks_of_residues (fun p => (ordinary r (n p+1) : ℤ)) (ordinary r (a+1) : ℤ)
    filter_upwards [] with p hp
    have hidx : n p + 1 = p*(a+1)+0 := by dsimp [n]; rw [Nat.mul_succ]; have := hp.pos; omega
    simp only [Int.cast_natCast, hidx]
    rw [ordinary_lucas hp hr' (a+1) 0 hp.pos, ordinary_zero, Nat.cast_one, mul_one]
  let Cfs (i : Fin 2) := if i = 0 then P else Q
  let seqs (i : Fin 2) (p : ℕ) : ℚ := if i = 0 then ordinary r (n p) else ordinary r (n p+1)
  let vals (i : Fin 2) : ℚ := if i = 0 then ordinary r a else ordinary r (a+1)
  have hv (i : Fin 2) : Tracks (seqs i) (vals i) := by
    fin_cases i <;> simp [seqs, vals, left, right]
  have hz : ∀ᶠ p in atTop, p.Prime → ∑ i, (Cfs i).eval ((n p : ℚ) : ℂ) * (seqs i p : ℂ) = 0 := by
    filter_upwards [eventually_ge_atTop (N+1)] with p hp _
    have hn : N ≤ n p := by dsimp [n]; omega
    simpa [Cfs, seqs, Fin.sum_univ_two] using h (n p) hn
  simpa [Cfs, vals, Fin.sum_univ_two] using transfer_samples Cfs tn hv hz

private theorem first_order_roots {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (P Q : ℂ[X]) {N : ℕ}
    (h : ∀ n ≥ N, P.eval (n : ℂ) * (ordinary r n : ℂ) +
        Q.eval (n : ℂ) * (ordinary r (n+1) : ℂ) = 0) : P.IsRoot (-1) ∧ Q.IsRoot (-1) := by
  have h0 := specialize_first_order hr P Q h 0
  have h1 := specialize_first_order hr P Q h 1
  have he : ordinary r 2 = 2 + 2^r := by simp [ordinary, sum_range_succ]; omega
  simp only [ordinary_zero, ordinary_at_one, Nat.zero_add, Nat.cast_one, mul_one,
    Nat.cast_ofNat] at h0
  simp only [ordinary_at_one, show 1+1=2 by decide, he, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat] at h1
  have hz : ((2 : ℂ)^r-2)*Q.eval (-1) = 0 := by linear_combination h1 - 2*h0
  have hn : (2 : ℂ)^r-2 ≠ 0 := by
    apply sub_ne_zero.mpr
    have lt : 2^1 < 2^r := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    exact_mod_cast (show (2:ℕ)^r ≠ 2 by simpa using lt.ne')
  have hq := (mul_eq_zero.mp hz).resolve_left hn
  exact ⟨by simpa [hq] using h0, hq⟩

/-- Repeatedly canceling a common root of both coefficients at `-1` forces
an eventual two-term relation to have zero coefficients. -/
theorem first_order_zero_of_shared_root (u : ℕ → ℂ) (N : ℕ)
    (hroots : ∀ A B : ℂ[X], (∀ n ≥ N, A.eval (n : ℂ)*u n + B.eval (n : ℂ)*u (n+1) = 0) →
      A.IsRoot (-1) ∧ B.IsRoot (-1)) (P Q : ℂ[X])
    (h : ∀ n ≥ N, P.eval (n : ℂ)*u n + Q.eval (n : ℂ)*u (n+1) = 0) : P = 0 := by
  by_contra hp
  obtain ⟨hp0,hq0⟩ := hroots P Q h
  obtain ⟨P',he⟩ := dvd_iff_isRoot.2 hp0
  obtain ⟨Q',hf⟩ := dvd_iff_isRoot.2 hq0
  have hp' : P' ≠ 0 := by rintro rfl; simp [he] at hp
  have hdeg : P'.natDegree < P.natDegree := by
    rw [he, Polynomial.natDegree_mul (X_sub_C_ne_zero _) hp', natDegree_X_sub_C]
    omega
  have ht (n : ℕ) (hn : N ≤ n) : P'.eval (n : ℂ) * u n +
      Q'.eval (n : ℂ) * u (n+1) = 0 := by
    have hs := h n hn
    rw [he, hf] at hs
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hs
    have hn' : (n : ℂ) - -1 ≠ 0 := by
      rw [sub_neg_eq_add]
      exact_mod_cast Nat.succ_ne_zero n
    apply (mul_eq_zero.mp _).resolve_left hn'
    linear_combination hs
  exact hp' (first_order_zero_of_shared_root u N hroots P' Q' ht)
termination_by P.natDegree
decreasing_by exact hdeg


/-- Every ordinary sum of odd exponent at least three excludes width one over the complex numbers. -/
theorem ordinary_odd_no_order_one {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) :
    ¬ HasPolynomialRecurrence (fun n => (ordinary r n : ℂ)) 1 := by
  rintro ⟨p, hp, _, N, h⟩
  apply hp
  apply first_order_zero_of_shared_root (fun n => (ordinary r n : ℂ)) N
    (fun A B h => first_order_roots hr h3 A B h) (p 0) (p 1)
  intro n hn
  simpa [sum_range_succ] using h n hn

/-- The least polynomial recurrence order of the ordinary cubic Franel sum over `ℂ` is two. -/
theorem ordinary_three_least_order : HasLeastRecurrenceOrder (fun n => (ordinary 3 n : ℂ)) 2 := by
  constructor
  · let p (j : ℕ) : ℂ[X] := if j = 0 then -8*(X+1)^2 else
      if j = 1 then -(7*X^2+21*X+16) else (X+2)^2
    refine ⟨p, ?_, ?_, 0, ?_⟩
    · intro H
      have := congrArg (fun f : ℂ[X] => f.eval 0) H
      norm_num [p] at this
    · intro H
      have := congrArg (fun f : ℂ[X] => f.eval 0) H
      norm_num [p] at this
    · intro n _
      have hs : ((n : ℂ)+2)^2 * (ordinary 3 (n+2) : ℂ) =
          (7*(n : ℂ)^2+21*n+16) * (ordinary 3 (n+1) : ℂ) +
          8*((n : ℂ)+1)^2 * (ordinary 3 n : ℂ) := by exact_mod_cast ordinary_three_step n
      simp [p, sum_range_succ]
      linear_combination hs
  · intro m hm
    by_contra hn
    have hlt : m < 2 := by omega
    interval_cases m
    · exact no_order_zero (K := ℂ) (u := fun n => (ordinary 3 n : ℂ))
        (fun n => by exact_mod_cast (ordinary_pos 3 n).ne') hm
    · exact ordinary_odd_no_order_one (by decide : Odd 3) (by decide) hm

end BinomialPowerSums
