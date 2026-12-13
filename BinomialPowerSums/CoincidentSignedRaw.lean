import BinomialPowerSums.HalfOddContraction

/-! # Integral bounds and high digits of the actual signed harmonic row -/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open Finset PowerSeries Companions
noncomputable section

def rawCoefficient (s n : ℕ) : ℚ := coeff 1 (row (-1) (s+1) n reciprocalWeight)

theorem raw_zero (s : ℕ) : rawCoefficient s 0 = 0 := by
  simp [rawCoefficient,row,side]

theorem raw_cleared (s n : ℕ) :
    ∃ z : ℤ, (Nat.lcmUpto n : ℚ) * rawCoefficient s n = z := by
  simpa only [rawCoefficient,pow_one] using scaled_coefficient_integral (-1) (s+1) n 1

private theorem cleared_norm {p M : ℕ} (hp : p.Prime) (hM : ¬p ∣ M) {x : ℚ}
    (h : ∃ z : ℤ, (M:ℚ)*x=z) : padicNorm p x ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := h
  have hh := padicNorm.of_int (p := p) z
  rwa [← hz,padicNorm.mul,(padicNorm.nat_eq_one_iff _).mpr hM,one_mul] at hh

theorem raw_before (r p n : ℕ) (hp : p.Prime) (hn : n < p) :
    padicNorm p (rawCoefficient r n) ≤ 1 := by
  apply cleared_norm hp (M := Nat.lcmUpto n)
  · intro hd
    have hh := hp.factorization_pos_of_dvd (Nat.lcmUpto_ne_zero n) hd
    rw [Nat.factorization_lcmUpto n hp,Nat.log_of_lt hn] at hh
    exact hh.false
  · exact raw_cleared r n

/-- Harmonic corrections have denominator weight at most one below the square of the prime. -/
theorem raw_small (r p n : ℕ) (hp : p.Prime) (hn : n < p^2) :
    padicNorm p ((p:ℚ)*rawCoefficient r n) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : n < p
  · rw [padicNorm.mul]
    exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _)
      (raw_before r p n hp hb)
  let M := Nat.lcmUpto n
  let D := M/p
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos,by omega⟩ : p ∈ Icc 1 n)
  have hD : ¬p ∣ D := by
    simpa only [pow_one] using primePower_lcm_unit (a := 1) (N := n) hp
      (by simpa only [pow_one] using le_of_not_gt hb) hn
  apply cleared_norm hp hD
  obtain ⟨z,hz⟩ := raw_cleared r n
  refine ⟨z,?_⟩
  rw [show (D:ℚ)*((p:ℚ)*rawCoefficient r n) =
    ((p*D:ℕ):ℚ)*rawCoefficient r n by push_cast; ring,
    Nat.mul_div_cancel' hpM]
  exact hz

theorem raw_lucas (s p n : ℕ) (hp : p.Prime) (ho : Odd p) (hn : n < p^2) :
    padicNorm p ((p:ℚ)*rawCoefficient s n -
      (LucasRelations.signedRow (s+1) (n%p) : ℚ)*rawCoefficient s (n/p)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : n < p
  · rw [Nat.div_eq_of_lt hb,raw_zero,mul_zero,sub_zero,padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) (raw_before s p n hp hb)).trans_lt
      (padicNorm.padicNorm_p_lt_one hp.one_lt)
  have he : p*(n/p)+n%p=n := Nat.div_add_mod n p
  simpa only [rawCoefficient,he] using HalfBlocks.signed_first_digit p (n/p) (n%p) s hp ho
    (Nat.mod_lt _ hp.pos) (by omega) (by omega)

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
