import BinomialPowerSums.ComparisonPositiveNewton
import BinomialPowerSums.GeometricDegreePrimes

/-! # The divided Taylor operators of a rational connection

Any fixed Euler curvature power expands in normalized Taylor operators
up to order b p with integral coefficients, all divisible by p^b.
The Newton calculation applies to any input vector.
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

/-- The n-th term in the Taylor expansion under z ↦ z(1+t). -/
def taylor (D : Connection QK V) (x : V) (n : ℕ) : V :=
  (z^n / (n.factorial : QK)) • D.deriv^[n] x

@[simp] theorem taylor_zero (x : V) : taylor D x 0 = x := by simp [taylor]

private theorem scalarEuler_factor (n : ℕ) :
    scalarEuler (z^n / (n.factorial : QK)) = (n : QK) * (z^n / (n.factorial : QK)) := by
  change z * Differential.deriv (z^n / (n.factorial : QK)) = _
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,
    Derivation.map_natCast,smul_zero,smul_zero,zero_add,smul_eq_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [Derivation.leibniz_pow,show Differential.deriv z = 1 from rationalParameter_X]
    simp only [Nat.succ_sub_one,smul_eq_mul,nsmul_eq_mul,pow_succ]
    ring

theorem euler_taylor (D : Connection QK V) (x : V) (n : ℕ) :
    euler D (taylor D x n) = n • taylor D x n + (n+1 : ℕ) • taylor D x (n+1) := by
  unfold taylor
  rw [euler_action,scalarEuler_factor,mul_smul,Nat.cast_smul_eq_nsmul]
  apply congrArg (n • (z^n / (n.factorial : QK)) • D.deriv^[n] x + ·)
  change (z^n / (n.factorial : QK)) • (shift D 0 (D.deriv^[n] x)) = _
  rw [shift,Rat.cast_zero,zero_smul,sub_zero,Function.iterate_succ_apply',
    ← Nat.cast_smul_eq_nsmul QK,smul_smul,smul_smul]
  apply congrArg (· • D.deriv (D.deriv^[n] x))
  have h : ((n+1 : ℕ) : QK) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hf : (n.factorial : QK) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

theorem psi_expansion (D : Connection QK V) (hp : p.Prime) (b : ℕ) (x : V) :
    ∃ c : Fin (b*p+1) → ℤ, (psi D p)^[b] x =
      p^b • ∑ i, c i • taylor D x i.val := by
  have h := AffineComparison.Newton.expansion (euler D) (taylor D x)
    (euler_taylor D x) hp b
  rw [taylor_zero] at h
  exact h

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
