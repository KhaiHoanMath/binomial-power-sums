import BinomialPowerSums.OrdinaryDenominators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # From prime exponents to the common denominator asymptotic -/

namespace BinomialPowerSums

open Finset Companions Filter Topology Real

private theorem small_prime_correction (q K D N : ℕ) (hN : 0 < N) (hD : 0 < D)
    (h : ∀ p > K, p.Prime → D.factorization p = q * p.log N) :
    Nat.lcmUpto N ^ q ≤ D * N ^ (q*(K+1)) := by
  let f := fun p : ℕ ↦ (p^(p.log N))^q
  let E := ∏ p ∈ range (K+1), f p
  have hpos (p : ℕ) : 0 < f p := by
    by_cases hp : p = 0
    · simp [hp, f]
    · exact pow_pos (pow_pos (Nat.pos_of_ne_zero hp) _) _
  have hE : 0 < E := prod_pos fun p _ ↦ hpos p
  have heD : Nat.lcmUpto N ^ q ∣ D*E := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ (Nat.lcmUpto_ne_zero _))
      (mul_ne_zero hD.ne' hE.ne')).mp
    intro p hp
    have hl : (Nat.lcmUpto N ^ q).factorization p = q * p.log N := by
      simp [Nat.factorization_pow, Nat.factorization_lcmUpto _ hp]
    rw [hl]
    by_cases hpk : p ≤ K
    · have hm : p ∈ range (K+1) := mem_range_succ_iff.mpr hpk
      have hdiv : p ^ (q * p.log N) ∣ D * E := by
        have hd : f p ∣ E := dvd_prod_of_mem f hm
        rw [Nat.mul_comm q, pow_mul]
        exact hd.trans (dvd_mul_left E D)
      exact (hp.pow_dvd_iff_le_factorization (mul_ne_zero hD.ne' hE.ne')).mp hdiv
    · rw [← h p (by omega) hp]
      exact (Nat.factorization_le_iff_dvd hD.ne' (mul_ne_zero hD.ne' hE.ne')).mpr
        (dvd_mul_right D E) p
  have hb : E ≤ (N^q)^(K+1) := by
    calc
      E ≤ ∏ _p ∈ range (K+1), N^q := by
        apply Finset.prod_le_prod' (fun p _ ↦ Nat.pow_le_pow_left (Nat.pow_log_le_self p hN.ne') q)
      _ = _ := by simp
  have := (Nat.le_of_dvd (Nat.mul_pos hD hE) heD).trans (Nat.mul_le_mul_left D hb)
  simpa [pow_mul] using this

/-- For every nonzero top coefficient, the logarithm of the common denominator
differs from `2J log(lcm(1,…,N))` by at most a constant times `log N`. -/
theorem ordinary_commonDenominator_log_bounds (r J N₀ : ℕ) (hr : 0 < r)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    ∃ K B : ℕ, 0 < B ∧ ∀ N ≥ max 1 N₀,
      let D := commonDenominator (fun n ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) N₀ N
      (2*J:ℝ)*Real.log (Nat.lcmUpto N) - K*Real.log N ≤ Real.log D ∧
      Real.log D ≤ (2*J:ℝ)*Real.log (Nat.lcmUpto N) + Real.log B := by
  obtain ⟨K, hk⟩ := ordinary_commonDenominator_exponent r J N₀ hr c hc
  obtain ⟨B, hB, hb⟩ := ordinary_commonDenominator_dvd r J c
  refine ⟨(2*J)*(K+1), B, hB, fun N hN ↦ ?_⟩
  let D := commonDenominator (fun n ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) N₀ N
  have hd : D ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun _ _ ↦ Rat.den_nz _)
  have hn : 0 < N := by omega
  have hl := small_prime_correction (2*J) K D N hn (Nat.pos_of_ne_zero hd)
    (fun p hp pp ↦ hk p hp pp N (by omega))
  have hu := Nat.le_of_dvd (Nat.mul_pos hB (pow_pos (Nat.lcmUpto_pos N) _)) (hb N₀ N)
  change _ ≤ Real.log (D : ℝ) ∧ Real.log (D : ℝ) ≤ _
  have hlpos : 0 < (Nat.lcmUpto N : ℝ) := by exact_mod_cast Nat.lcmUpto_pos N
  have hl' : Real.log ((Nat.lcmUpto N : ℝ)^(2*J)) ≤
      Real.log ((D : ℝ)* (N : ℝ)^((2*J)*(K+1))) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hl
  have hu' : Real.log (D : ℝ) ≤ Real.log ((B : ℝ)*(Nat.lcmUpto N : ℝ)^(2*J)) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hu
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hu'
  push_cast at *
  constructor <;> linarith

end BinomialPowerSums
