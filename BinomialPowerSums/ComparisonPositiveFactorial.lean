import BinomialPowerSums.GeometricDegreePrimes

/-! # The factorial below a fixed multiple of the prime

For p > j and n < (j+1)p the scalar p^j/n! is integral at p. Thus
in this interval a divided derivative costs at most j powers of p
already at the level of the ambient rational connection.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {p b j r n : ℕ} {P : ℕ → ℕ}

variable [Fact p.Prime]

private theorem factorial_valuation (hj : j < p) (hn : n < (j+1)*p) :
    padicValNat p n.factorial ≤ j := by
  have hp : p.Prime := Fact.out
  have hdiv : n / p ≤ j := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr hn)
  rw [← padicValNat_mul_div_factorial (p := p) n,padicValNat_factorial_mul]
  have h₀ : padicValNat p (n / p).factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => (hp.dvd_factorial.mp h).not_gt (hdiv.trans_lt hj))
  rwa [h₀,zero_add]

private theorem factorial_norm (hj : j < p) (hn : n < (j+1)*p) :
    padicNorm p ((p:ℚ)^j / n.factorial) ≤ 1 := by
  have hp : 1 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h₁ : (p^j : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₂ : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h₃ : ((p^j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  rw [← Nat.cast_pow,padicNorm.div,div_le_iff₀ (lt_of_le_of_ne (padicNorm.nonneg _)
    (padicNorm.nonzero h₂).symm),one_mul,padicNorm.eq_zpow_of_nonzero h₃,
    padicNorm.eq_zpow_of_nonzero h₂,padicValRat.of_nat,padicValRat.of_nat,
    padicValNat.prime_pow]
  exact zpow_le_zpow_right₀ hp.le (neg_le_neg (Int.ofNat_le.mpr (factorial_valuation hj hn)))

theorem factorial_good (hj : j < p) (hn : n < (j+1)*p) :
    Good p (baseMap ((p:QK)^j / n.factorial)) := by
  let q : ℚ := (p:ℚ)^j / n.factorial
  have h : baseMap ((p:QK)^j / n.factorial) = algebraMap ℂ L (q:ℂ) := by
    simp [q,map_div₀,map_pow]
  intro m
  rw [h,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single]
  split
  · exact ⟨q,rfl,factorial_norm hj hn⟩
  · exact Integral.zero

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
