module

public import BinomialPowerSums.FormalNilpotentMonodromy

/-! # Holomorphic solutions of a nilpotent-residue system

The log-free solutions of `δY=A Y` are precisely `P(x)c`, where `P` is
the normalized gauge and the residue annihilates the constant `c`.
This proves the formal Taylor criterion for arbitrary nilpotent residues,
without an assumed full solution space.
-/

@[expose] public section

noncomputable section

namespace BinomialPowerSums.FormalNilpotentLogarithm

open Polynomial

variable {R : Type*} [Ring R] [Algebra ℚ R]

theorem exponential_mul_constant {N c : R} (hN : IsNilpotent N) (hc : N * c = 0) :
    exponential N * C c = C c := by
  apply Polynomial.ext
  intro n
  rw [coeff_mul_C, coeff_exponential hN]
  cases n with
  | zero => simp
  | succ n =>
    rw [smul_mul_assoc, pow_succ, mul_assoc, hc, mul_zero, smul_zero]
    simp

end BinomialPowerSums.FormalNilpotentLogarithm

namespace BinomialPowerSums.FormalNilpotentGauge

open PowerSeries

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- A Taylor solution's initial value is annihilated by the residue. -/
theorem residue_kills_initial (A Y : R⟦X⟧)
    (hY : euler (K := ℚ) Y = A * Y) : coeff 0 A * coeff 0 Y = 0 := by
  have h := congrArg (coeff 0) hY
  rw [coeff_euler, coeff_mul_split] at h
  simpa only [Nat.cast_zero, zero_smul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    using h.symm

/-- Every residue-kernel initial value lifts to a Taylor solution. -/
theorem taylor_solution (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (c : R) (hc : coeff 0 A * c = 0) :
    euler (K := ℚ) (gauge (K := ℚ) A hA * C c) = A * (gauge (K := ℚ) A hA * C c) := by
  rw [euler_mul, gauge_equation, euler_C, mul_zero, add_zero, sub_mul, mul_assoc, mul_assoc,
    ← map_mul, hc, map_zero, mul_zero, sub_zero]

/-- Exact classification of every Taylor solution, with its canonical initial value. -/
theorem taylor_solution_iff (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) (Y : R⟦X⟧) :
    euler (K := ℚ) Y = A * Y ↔
      coeff 0 A * coeff 0 Y = 0 ∧ Y = gauge (K := ℚ) A hA * C (coeff 0 Y) := by
  constructor
  · intro hY
    have hc := residue_kills_initial A Y hY
    refine ⟨hc, ?_⟩
    have hs : FormalNilpotentFundamental.derivative (FormalNilpotentFundamental.lift Y) =
        FormalNilpotentFundamental.lift A * FormalNilpotentFundamental.lift Y := by
      rw [FormalNilpotentFundamental.derivative_lift, hY, map_mul]
    have he := FormalNilpotentFundamental.solution_eq_fundamental A hA
      (FormalNilpotentFundamental.lift Y) hs
    have hi : FormalNilpotentFundamental.initial (FormalNilpotentFundamental.lift Y) =
        coeff 0 Y := by
      rw [FormalNilpotentFundamental.initial_apply]
      simp [FormalNilpotentFundamental.lift, coeff_map]
    rw [hi, FormalNilpotentFundamental.fundamental,
      FormalNilpotentFundamental.constant_apply, mul_assoc, ← map_mul,
      FormalNilpotentLogarithm.exponential_mul_constant hA hc] at he
    apply PowerSeries.ext
    intro n
    have hen := congrArg (fun f => (coeff n f).coeff 0) he
    simpa only [FormalNilpotentFundamental.lift, coeff_mul_C, coeff_map,
      Polynomial.coeff_mul_C, Polynomial.coeff_C_zero] using hen
  · rintro ⟨hc, hY⟩
    conv_lhs => rw [hY]
    rw [taylor_solution A hA _ hc, ← hY]

/-- Existence and uniqueness of a Taylor solution for each admissible initial value. -/
theorem existsUnique_taylor_solution (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (c : R) (hc : coeff 0 A * c = 0) :
    ∃! Y : R⟦X⟧, euler (K := ℚ) Y = A * Y ∧ coeff 0 Y = c := by
  refine ⟨gauge (K := ℚ) A hA * C c, ⟨taylor_solution A hA c hc, ?_⟩, ?_⟩
  · rw [coeff_mul_C, coeff_zero_eq_constantCoeff_apply, constantCoeff_gauge, one_mul]
  · intro Y hY
    rw [((taylor_solution_iff A hA Y).mp hY.1).2, hY.2]

end BinomialPowerSums.FormalNilpotentGauge

namespace BinomialPowerSums.FormalNilpotentFundamental

open PowerSeries

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- In the complete formal solution space, the monodromy-invariant
solutions are exactly the log-free Taylor solutions. -/
theorem translation_fixed_iff_taylor (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (Y : LogSeries R) (hY : derivative Y = lift A * Y) :
    translation Y = Y ↔ ∃ Z : R⟦X⟧, lift Z = Y := by
  constructor
  · intro hfixed
    have hc := (translation_fixed_iff A hA Y hY).mp hfixed
    refine ⟨FormalNilpotentGauge.gauge (K := ℚ) A hA * C (initial Y), ?_⟩
    symm
    calc
      Y = fundamental A hA * constant (initial Y) := solution_eq_fundamental A hA Y hY
      _ = lift (FormalNilpotentGauge.gauge (K := ℚ) A hA) *
          C (Polynomial.C (initial Y)) := by
        rw [fundamental, constant_apply, mul_assoc, ← map_mul,
          FormalNilpotentLogarithm.exponential_mul_constant hA hc]
      _ = lift (FormalNilpotentGauge.gauge (K := ℚ) A hA * C (initial Y)) := by
        rw [map_mul]
        simp only [lift, PowerSeries.map_C]
  · rintro ⟨Z, rfl⟩
    exact translation_lift Z

end BinomialPowerSums.FormalNilpotentFundamental
