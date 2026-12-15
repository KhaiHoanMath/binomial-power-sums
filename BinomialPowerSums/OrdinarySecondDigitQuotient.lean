import BinomialPowerSums.OrdinarySecondDigitAlgebra
import BinomialPowerSums.CoincidentHarmonicSeparation

/-!
# A two-digit expansion after division by the seed

Write `E` for substitution of the p-th power of the variable. The first
correction to a normalized companion `Y` factors as `λ * E(θ Y)`, with
`θ` the Euler operator. The series `λ` depends on the exponent and the
prime, and is common to every deformation degree. Its coefficients below
`p` equal those of the normalized harmonic row. Higher coefficients
incorporate carries from preceding blocks.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries Finset HarmonicDigits Companions AperyConstants
open scoped PowerSeries
noncomputable section

variable {p r d : ℕ}

def raw (r d : ℕ) : ℚ⟦X⟧ := mk (fun n ↦ coeff d (ordinarySeries r n))

def quotient (r d : ℕ) : ℚ⟦X⟧ := raw r d * HarmonicDigits.inverse r

def low (p : ℕ) (f : ℚ⟦X⟧) : ℚ⟦X⟧ := trunc p f

/-- The common multiplier of the Euler derivative for a single exponent. -/
def multiplier (r p : ℕ) (hp : p ≠ 0) : ℚ⟦X⟧ :=
  HarmonicDigits.inverse r * (low p (HarmonicDigits.harmonic r) * expand p hp (seed r))

theorem raw_zero (r : ℕ) : raw r 0 = seed r := by
  ext n
  rw [raw,coeff_mk,coeff_seed]
  exact ordinaryCompanion_zero r n

theorem seed_quotient (r d : ℕ) : seed r * quotient r d = raw r d := by
  rw [quotient,mul_left_comm,seed_inverse,mul_one]

theorem raw_before (hp : p.Prime) (r d : ℕ) {n : ℕ} (hn : n < p) :
    padicNorm p (coeff n (raw r d)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz,_⟩ := OrdinarySquare.lift_short 1 r d hp hn
  have hu : padicNorm p ((OrdinarySquare.den p : ℚ)^d) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (OrdinarySquare.den p^d)).mpr
      (fun h ↦ OrdinarySquare.den_unit hp (hp.dvd_of_dvd_pow h))
  have hh := padicNorm.of_int (p:=p) z
  rw [← hz,padicNorm.mul,hu,one_mul] at hh
  rw [raw,coeff_mk]
  exact hh

theorem quotient_before (hp : p.Prime) (r d : ℕ) {n : ℕ} (hn : n < p) :
    padicNorm p (coeff n (quotient r d)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [quotient,coeff_mul]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨i,j⟩ hij
  have he : i+j=n := mem_antidiagonal.mp hij
  rw [padicNorm.mul]
  exact mul_le_one₀ (raw_before hp r d (by omega)) (padicNorm.nonneg _) (inverse_integral _ _ _ hp)

theorem expanded (hp : p.Prime) (f : ℚ⟦X⟧) (hf : ∀ i < p,padicNorm p (coeff i f) ≤ 1) :
    Bounded p (expand p hp.ne_zero f) := by
  intro n hn
  rw [coeff_expand]
  split_ifs
  · exact hf _ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_two] using hn))
  · simp

theorem truncated (_hp : p.Prime) (f : ℚ⟦X⟧) (hf : ∀ i < p,padicNorm p (coeff i f) ≤ 1) :
    Bounded p (low p f) := by
  intro n _
  rw [low,Polynomial.coeff_coe,coeff_trunc]
  split_ifs with h
  · exact hf _ h
  · simp

theorem expanded_euler (hp : p.Prime) (f : ℚ⟦X⟧) (hf : ∀ i < p,padicNorm p (coeff i f) ≤ 1) :
    Bounded p (expand p hp.ne_zero (euler f)) := by
  let : Fact p.Prime := ⟨hp⟩
  apply expanded hp
  intro i hi
  rw [coeff_euler,padicNorm.mul]
  exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) (hf _ hi)

theorem bounded_harmonic (r : ℕ) (hp : p.Prime) : Bounded p (low p (HarmonicDigits.harmonic r)) := by
  apply truncated hp
  intro i hi
  rw [coeff_harmonic]
  exact harmonicCorrection_before_prime r p i hp hi

theorem bounded_multiplier (r : ℕ) (hp : p.Prime) : Bounded p (multiplier r p hp.ne_zero) := by
  let : Fact p.Prime := ⟨hp⟩
  apply Bounded.mul hp (fun i _ ↦ inverse_integral r p i hp)
  apply (bounded_harmonic r hp).mul hp
  apply expanded hp
  intro i _
  rw [coeff_seed]
  exact padicNorm.of_nat _

end
end BinomialPowerSums.Coincident.DigitTangent
