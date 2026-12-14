module

public import BinomialPowerSums.FormalNilpotentGauge
public import BinomialPowerSums.FormalNilpotentLogarithm

/-! # Formal logarithmic fundamental solutions with nilpotent residue

The normalized gauge produces an actual invertible fundamental solution
`P(x) exp(A(0)L)` in the ring of power series with polynomial logarithmic
coefficients.  The Euler derivative differentiates `x` and sends `L` to
one.  Formal logarithm translation acts by the constant matrix `exp(A(0))`.
-/

@[expose] public section

noncomputable section

namespace BinomialPowerSums.FormalNilpotentGauge

open PowerSeries

variable {K R S : Type*} [Field K] [Ring R] [Algebra K R]

theorem euler_add (f g : R⟦X⟧) :
    euler (K := K) (f + g) = euler (K := K) f + euler (K := K) g := by
  ext n
  simp only [coeff_euler, map_add, smul_add]

theorem euler_C (r : R) : euler (K := K) (C r) = 0 := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp
  · simp [coeff_euler, coeff_C, hn]

/-- The coefficientwise Euler operator satisfies the noncommutative product rule. -/
theorem euler_mul (f g : R⟦X⟧) :
    euler (K := K) (f * g) = euler (K := K) f * g + f * euler (K := K) g := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_euler, map_add, coeff_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, Nat.cast_add, add_smul,
    smul_mul_assoc, mul_smul_comm]

theorem euler_map [Ring S] [Algebra K S] (f : R →ₐ[K] S) (p : R⟦X⟧) :
    euler (K := K) (map f.toRingHom p) = map f.toRingHom (euler (K := K) p) := by
  ext n
  simp only [coeff_euler, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]

end BinomialPowerSums.FormalNilpotentGauge

namespace BinomialPowerSums.FormalNilpotentFundamental

open PowerSeries
open FormalNilpotentGauge

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- Formal Taylor series with polynomial coefficients in a logarithm. -/
abbrev LogSeries (R : Type*) [Ring R] := PowerSeries (Polynomial R)

/-- Embed log-free power series into formal logarithmic series. -/
def lift : R⟦X⟧ →+* LogSeries R := PowerSeries.map Polynomial.C

/-- Differentiate only the formal logarithm in each coefficient. -/
def logDerivative (f : LogSeries R) : LogSeries R :=
  PowerSeries.mk (fun n => Polynomial.derivative (coeff n f))

/-- The total Euler derivative: `x d/dx + d/dL`. -/
def derivative (f : LogSeries R) : LogSeries R :=
  euler (K := ℚ) f + logDerivative f

omit [Algebra ℚ R] in
@[simp] theorem coeff_logDerivative (f : LogSeries R) (n : ℕ) :
    coeff n (logDerivative f) = Polynomial.derivative (coeff n f) := coeff_mk _ _

@[simp] theorem coeff_derivative (f : LogSeries R) (n : ℕ) :
    coeff n (derivative f) = (n : ℚ) • coeff n f + Polynomial.derivative (coeff n f) := by
  simp only [derivative, map_add, coeff_euler, coeff_logDerivative]

omit [Algebra ℚ R] in
theorem logDerivative_mul (f g : LogSeries R) :
    logDerivative (f * g) = logDerivative f * g + f * logDerivative g := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_logDerivative, map_add, coeff_mul, map_sum,
    Polynomial.derivative_mul, ← Finset.sum_add_distrib]

theorem derivative_mul (f g : LogSeries R) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  rw [derivative, euler_mul, logDerivative_mul, derivative, derivative]
  noncomm_ring

@[simp] theorem derivative_lift (f : R⟦X⟧) :
    derivative (lift f) = lift (euler (K := ℚ) f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_derivative, lift, coeff_map, coeff_euler, Polynomial.derivative_C,
    add_zero, Nat.cast_smul_eq_nsmul, map_nsmul]

@[simp] theorem derivative_C (p : Polynomial R) :
    derivative (C p) = C (Polynomial.derivative p) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [coeff_derivative, coeff_zero_C, Nat.cast_zero, zero_smul, zero_add]
  · simp [coeff_derivative, coeff_C, hn]

@[simp] theorem derivative_one : derivative (1 : LogSeries R) = 0 := by
  rw [← map_one (C : Polynomial R →+* LogSeries R), derivative_C]
  simp

/-- The constructed logarithmic fundamental matrix. -/
def fundamental (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) : LogSeries R :=
  lift (gauge (K := ℚ) A hA) * C (FormalNilpotentLogarithm.exponential (coeff 0 A))

theorem fundamental_isUnit (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) :
    IsUnit (fundamental A hA) :=
  ((gauge_isUnit (K := ℚ) A hA).map lift).mul
    ((FormalNilpotentLogarithm.exponential_isUnit hA).map C)

/-- The fundamental matrix solves the original system, not just its residue equation. -/
theorem fundamental_equation (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) :
    derivative (fundamental A hA) = lift A * fundamental A hA := by
  rw [fundamental, derivative_mul, derivative_lift, derivative_C,
    gauge_equation, map_sub, map_mul, FormalNilpotentLogarithm.derivative_exponential hA,
    map_mul]
  have hl : lift (C (coeff 0 A)) = C (Polynomial.C (coeff 0 A)) :=
    PowerSeries.map_C Polynomial.C _
  rw [hl, map_mul]
  noncomm_ring

/-- The formal local monodromy, acting by translation of the logarithm. -/
def translation : LogSeries R →+* LogSeries R :=
  PowerSeries.map FormalNilpotentLogarithm.translation

omit [Algebra ℚ R] in
@[simp] theorem translation_lift (f : R⟦X⟧) : translation (lift f) = lift f := by
  apply PowerSeries.ext
  intro n
  simp [translation, lift, coeff_map]

/-- The monodromy of the actual formal system is the finite residue exponential. -/
theorem translation_fundamental (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) :
    translation (fundamental A hA) =
      fundamental A hA * C (Polynomial.C (IsNilpotent.exp (coeff 0 A))) := by
  rw [fundamental, map_mul, translation_lift]
  change lift (gauge (K := ℚ) A hA) *
    PowerSeries.map FormalNilpotentLogarithm.translation
      (C (FormalNilpotentLogarithm.exponential (coeff 0 A))) = _
  rw [PowerSeries.map_C, FormalNilpotentLogarithm.translation_exponential hA, map_mul,
    mul_assoc]

end BinomialPowerSums.FormalNilpotentFundamental
