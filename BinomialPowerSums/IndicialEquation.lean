import BinomialPowerSums.DifferentialWindows

/-! # The indicial coefficient at a new denominator prime -/

namespace BinomialPowerSums.DifferentialBound

open Filter Finset ArithmeticTransfer Polynomial

private theorem integral_evaluations (Q : ℚ[X]) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℕ, padicNorm p (Q.eval (n:ℚ)) ≤ 1 := by
  induction Q using Polynomial.induction_on' with
  | add A B ha hb =>
    filter_upwards [ha,hb] with p hA hB hp n
    let _ : Fact p.Prime := ⟨hp⟩
    exact (by simpa only [eval_add] using (padicNorm.nonarchimedean (p:=p) (q:=A.eval (n:ℚ)) (r:=B.eval (n:ℚ))).trans (max_le (hA hp n) (hB hp n)))
  | monomial i a =>
    filter_upwards [(Tracks.const a).integral] with p h hp n
    let _ : Fact p.Prime := ⟨hp⟩
    have hn : padicNorm p ((n:ℚ)^i) ≤ 1 := by exact_mod_cast padicNorm.of_int (p:=p) ((n:ℤ)^i)
    simpa only [eval_monomial,padicNorm.mul] using mul_le_one₀ (h hp) (padicNorm.nonneg _) hn

private def summand {m : ℕ} (P : Fin (m+1) → ℚ[X]) (u : ℕ → ℚ) (n : ℕ) (i : Fin (m+1)) : ℚ :=
  if i.val≤n then (P i).eval (n:ℚ)*u (n-i.val) else 0

private theorem first_eq {m : ℕ} (P : Fin (m+1) → ℚ[X]) (u : ℕ → ℚ)
    (he : EulerEquation P u) (n : ℕ) :
    (P 0).eval (n:ℚ)*u n = -∑ i ∈ univ.erase 0, summand P u n i := by
  have hh := Finset.add_sum_erase univ (summand P u n) (mem_univ (0:Fin (m+1)))
  rw [show ∑ i,summand P u n i = 0 from he n] at hh
  exact eq_neg_of_add_eq_zero_left (by simpa [summand] using hh)

/-- A gain of w powers of p forces the first recurrence coefficient to vanish
to precision p^w, for all sufficiently large primes. -/
theorem norm_first_of_window {m w t : ℕ} (P : Fin (m+1) → ℚ[X]) (u : ℕ → ℚ) (I : ℕ → ℕ)
    (he : EulerEquation P u) (hw : PrimeWindow u I w t) :
    ∀ᶠ p : ℕ in atTop, p.Prime → padicNorm p ((P 0).eval (I p:ℚ)) ≤ ((p:ℚ)⁻¹)^w := by
  filter_upwards [hw,eventually_all.mpr (fun i ↦ integral_evaluations (P i))] with p hwin hcoef hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hbig,hsmall⟩ := hwin hp
  have hpp : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have hsum : padicNorm p (∑ i ∈ univ.erase 0, summand P u (I p) i) ≤ (p:ℚ)^t := by
    apply padicNorm.sum_le' _ (by positivity)
    intro i hi
    have hne := (mem_erase.mp hi).1
    have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun hz ↦ hne (Fin.ext (by simpa only [Fin.val_zero] using hz)))
    unfold summand
    split_ifs with hh
    · rw [padicNorm.mul]
      exact (mul_le_of_le_one_left (padicNorm.nonneg _) (hcoef i hp _)).trans (hsmall _ (by omega))
    · simp [pow_nonneg hpp.le t]
  have h := congrArg (padicNorm p) (first_eq P u he (I p))
  rw [padicNorm.mul,hbig,padicNorm.neg,pow_add,←mul_assoc] at h
  have hx : padicNorm p ((P 0).eval (I p:ℚ))*(p:ℚ)^w ≤ 1 := by
    apply (le_of_mul_le_mul_right _ (pow_pos hpp t))
    simpa only [one_mul] using h.le.trans hsum
  rw [inv_pow,← one_div]
  exact (le_div_iff₀ (pow_pos hpp w)).mpr hx

/-- When the only possible nonnegative integral indicial root is zero, two
ordinary Taylor-series solutions are proportional from their constant term. -/
theorem unique_from_constant {m : ℕ} (P : Fin (m+1) → ℚ[X]) (u f : ℕ → ℚ)
    (hu : EulerEquation P u) (hf : EulerEquation P f)
    (hp : ∀ n : ℕ, 0<n → (P 0).eval (n:ℚ) ≠ 0) (h0 : f 0 ≠ 0) :
    ∀ n, u n = (u 0/f 0)*f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n; exact (div_mul_cancel₀ _ h0).symm
    have hn : 0<n := Nat.pos_of_ne_zero hz
    apply mul_left_cancel₀ (hp n hn)
    rw [first_eq P u hu n, mul_left_comm, first_eq P f hf n, mul_neg, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hne := (mem_erase.mp hi).1
    have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext (by simpa only [Fin.val_zero] using h)))
    unfold summand
    split_ifs with hi
    · rw [ih (n-i.val) (by omega)]
      ring
    · rw [mul_zero]

end BinomialPowerSums.DifferentialBound
