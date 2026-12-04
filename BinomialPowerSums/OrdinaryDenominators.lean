import BinomialPowerSums.OrdinaryGrade

/-! # Exact denominator exponents for the ordinary companions

Exceptional primes are bounded in terms of the finitely many coefficients,
the top companion, and the first index of the tail. -/

namespace BinomialPowerSums

open Finset Companions

/-- The exponent of `p` in the reduced denominator of a rational number. -/
def denExponent (p : ℕ) (x : ℚ) : ℕ := x.den.factorization p

/-- Least common multiple of the denominators on a finite part of a tail. -/
def commonDenominator (u : ℕ → ℚ) (N₀ N : ℕ) : ℕ :=
  (Icc N₀ N).lcm (fun n ↦ (u n).den)

theorem ord_mono {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) (h : d ∣ m) (p : ℕ) :
    d.factorization p ≤ m.factorization p :=
  (Nat.factorization_le_iff_dvd hd hm).mpr h p

private theorem denExponent_mul_le (p : ℕ) (x y : ℚ) :
    denExponent p (x*y) ≤ denExponent p x + denExponent p y := by
  simpa [denExponent, Nat.factorization_mul x.den_nz y.den_nz] using
    ord_mono (x*y).den_nz (mul_ne_zero x.den_nz y.den_nz) (Rat.mul_den_dvd x y) p

private theorem denExponent_sub_le (p : ℕ) (x y : ℚ) :
    denExponent p (x-y) ≤ max (denExponent p x) (denExponent p y) := by
  simpa [denExponent, Nat.factorization_lcm x.den_nz y.den_nz] using
    ord_mono (x-y).den_nz (Nat.lcm_ne_zero x.den_nz y.den_nz) (Rat.sub_den_dvd_lcm x y) p

theorem denExponent_add_eq (p : ℕ) {x y : ℚ} (hxy : denExponent p x < denExponent p y) :
    denExponent p (x+y) = denExponent p y := by
  have hu := denExponent_sub_le p x (-y)
  have hl := denExponent_sub_le p (x+y) x
  simp only [sub_neg_eq_add, add_sub_cancel_left] at hu hl
  have hn : denExponent p (-y) = denExponent p y := by simp [denExponent]
  rw [hn] at hu
  omega

/-- The denominator exponent of the top summand at a prime power.
The exceptional primes divide an explicit binomial coefficient times two. -/
theorem ordinaryCompanion_primePower_exponent {p : ℕ} (hp : p.Prime) (r j a : ℕ)
    (hgood : ¬ p ∣ 2 * (r+2*j).choose r) :
    denExponent p (ordinaryCompanion (r+1) j (p^a)) = 2*j*a := by
  have hlow := (hp.pow_dvd_iff_le_factorization (Rat.den_nz _)).mp
    (ordinaryCompanion_primePower_den r j p a hp hgood)
  have hclear := ordinaryCompanion_integral (r+1) j (p^a)
  have hd : (ordinaryCompanion (r+1) j (p^a)).den ∣ Nat.lcmUpto (p^a)^(2*j) := by
    apply den_dvd_of_clear
    simpa using hclear
  have hu := ord_mono (Rat.den_nz _) (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)) hd p
  simp [Nat.factorization_pow, Nat.factorization_lcmUpto _ hp, Nat.log_pow hp.one_lt] at hu
  simpa [denExponent, Nat.mul_comm a] using (le_antisymm hu (by simpa [mul_comm] using hlow))

private theorem combo_clearing (r J : ℕ) (c : ℕ → ℚ) :
    ∃ B : ℕ, 0 < B ∧ ∀ n,
      (∑ j ∈ range (J+1), c j * ordinaryCompanion r j n).den ∣
        B * Nat.lcmUpto n ^ (2*J) := by
  let B := ∏ j ∈ range (J+1), (c j).den
  refine ⟨B, prod_pos fun j _ ↦ (c j).den_pos, fun n ↦ den_sum_dvd _ _ _ fun j hj ↦ ?_⟩
  have hden : (ordinaryCompanion r j n).den ∣ Nat.lcmUpto n ^ (2*j) := by
    apply den_dvd_of_clear
    simpa using ordinaryCompanion_integral r j n
  have hle : j ≤ J := by simpa using hj
  exact (Rat.mul_den_dvd _ _).trans <| Nat.mul_dvd_mul (dvd_prod_of_mem _ hj)
    (hden.trans (pow_dvd_pow _ (by omega)))

/-- A uniform integer times `lcm(1,…,N)^(2J)` clears every denominator on
the interval, including after restriction to any tail. -/
theorem ordinary_commonDenominator_dvd (r J : ℕ) (c : ℕ → ℚ) :
    ∃ B : ℕ, 0 < B ∧ ∀ N₀ N, commonDenominator
      (fun n ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) N₀ N ∣
      B * Nat.lcmUpto N ^ (2*J) := by
  obtain ⟨B, hB, h⟩ := combo_clearing r J c
  refine ⟨B, hB, fun N₀ N ↦ Finset.lcm_dvd fun n hn ↦ (h n).trans ?_⟩
  exact Nat.mul_dvd_mul_left B
    (pow_dvd_pow_of_dvd (lcmUpto_dvd_of_le (mem_Icc.mp hn).2) _)


/-- Uniform valuation bound for an arbitrary rational ordinary companion combination. -/
theorem combo_exponent_upper (r J : ℕ) (c : ℕ → ℚ) :
    ∃ B : ℕ, ∀ p > B, p.Prime → ∀ n,
      denExponent p (∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) ≤ 2*J*p.log n := by
  obtain ⟨B, hB, h⟩ := combo_clearing r J c
  refine ⟨B, fun p hp pp n ↦ ?_⟩
  have hn : ¬p ∣ B := fun hd ↦ hp.not_ge (Nat.le_of_dvd hB hd)
  have hl := Nat.lcmUpto_ne_zero n
  have he := ord_mono (Rat.den_nz _) (mul_ne_zero hB.ne' (pow_ne_zero _ hl)) (h n) p
  simpa [denExponent, Nat.factorization_mul hB.ne' (pow_ne_zero _ hl),
    Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_pow,
    Nat.factorization_lcmUpto n pp] using he

private theorem denExponent_zero_of_lt {p : ℕ} {x : ℚ} (h : x.den < p) :
    denExponent p x = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun hd ↦ h.not_ge (Nat.le_of_dvd x.den_pos hd)

theorem denExponent_smul_of_unit {p : ℕ} {c : ℚ} (hc : c ≠ 0)
    (hu : c.den < p) (hv : (c⁻¹).den < p) (x : ℚ) :
    denExponent p (c*x) = denExponent p x := by
  have ha := denExponent_mul_le p c x
  have hb := denExponent_mul_le p c⁻¹ (c*x)
  rw [denExponent_zero_of_lt hu, zero_add] at ha
  rw [denExponent_zero_of_lt hv, zero_add, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hb
  exact le_antisymm ha hb

/-- Exact denominator exponent at all positive powers of every sufficiently
large prime for an arbitrary ordinary companion sum. -/
theorem ordinary_combination_primePower_exponent (r J : ℕ) (hr : 0 < r)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    ∃ K : ℕ, ∀ p > K, p.Prime → ∀ a, 0 < a →
      denExponent p (∑ j ∈ range (J+1), c j * ordinaryCompanion r j (p^a)) = 2*J*a := by
  cases J with
  | zero =>
    obtain ⟨B, h⟩ := combo_exponent_upper r 0 c
    refine ⟨B, fun p hp pp a _ ↦ ?_⟩
    simpa using h p hp pp (p^a)
  | succ J =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨B, h⟩ := combo_exponent_upper (k+1) J c
    let C := 2 * (k+2*(J+1)).choose k
    have hC : 0 < C := Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
    refine ⟨B+C+(c (J+1)).den+((c (J+1))⁻¹).den, fun p hp pp a ha ↦ ?_⟩
    have hb := h p (by omega) pp (p^a)
    rw [Nat.log_pow pp.one_lt] at hb
    have hgood : ¬p ∣ C := fun hd ↦ (show C < p by omega).not_ge (Nat.le_of_dvd hC hd)
    have ht := ordinaryCompanion_primePower_exponent pp k (J+1) a hgood
    rw [sum_range_succ]
    have htop := denExponent_smul_of_unit (p := p) hc (by omega) (by omega)
      (ordinaryCompanion (k+1) (J+1) (p^a))
    rw [ht] at htop
    apply (denExponent_add_eq p ?_).trans htop
    rw [htop]
    exact hb.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) ha)

/-- Outside a fixed finite set of primes, the denominator lcm on every
sufficiently long interval has the precise prime exponent in Theorem 7.1.1. -/
theorem ordinary_commonDenominator_exponent (r J N₀ : ℕ) (hr : 0 < r)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    ∃ K : ℕ, ∀ p > K, p.Prime → ∀ N ≥ N₀,
      (commonDenominator
        (fun n ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) N₀ N).factorization p =
        2*J*p.log N := by
  obtain ⟨A, hA⟩ := ordinary_combination_primePower_exponent r J hr c hc
  obtain ⟨B, hB⟩ := combo_exponent_upper r J c
  refine ⟨A+B+N₀, fun p hp pp N hn ↦ ?_⟩
  rw [commonDenominator, Finset.factorization_lcm (fun _ _ ↦ Rat.den_nz _) p]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn'
    exact (hB p (by omega) pp n).trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (mem_Icc.mp hn').2))
  · by_cases hle : p ≤ N
    · have hN : N ≠ 0 := by have := pp.pos; omega
      have ha : 0 < p.log N := by
        apply (Nat.le_log_iff_pow_le pp.one_lt hN).2
        simpa using hle
      have hpw : p ≤ p^(p.log N) := by simpa using
        (Nat.pow_le_pow_right pp.pos (show 1 ≤ p.log N from ha))
      have hm : p^(p.log N) ∈ Icc N₀ N := mem_Icc.mpr
        ⟨(show N₀ ≤ p by omega).trans hpw, Nat.pow_log_le_self p hN⟩
      rw [← hA p (by omega) pp (p.log N) ha]
      exact Finset.le_sup (f := fun n ↦ denExponent p (∑ j ∈ range (J+1), c j * ordinaryCompanion r j n)) hm
    · simp [Nat.log_of_lt (by omega : N < p)]

end BinomialPowerSums
