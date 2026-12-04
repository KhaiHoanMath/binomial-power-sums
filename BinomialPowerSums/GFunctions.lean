import BinomialPowerSums.CompanionHeight
import BinomialPowerSums.DifferentialEquation
import BinomialPowerSums.OrdinaryDenominators
import BinomialPowerSums.AlternatingGrade

/-!
# Rational G-functions and their exact denominator grades

For rational coefficients there is a single archimedean absolute value.
The three defining conditions are D-finiteness, exponential coefficient
height, and an exponential bound for the common denominator of the first
coefficients. Chebyshev's upper estimate makes the denominator condition
automatic at every finite denominator grade.
-/

namespace BinomialPowerSums

open Finset Filter Companions DifferentialEquation

/-- The usual G-function conditions for a series with rational coefficients. -/
def IsRationalGFunction (u : ℕ → ℚ) : Prop :=
  DFinite (PowerSeries.mk u) ∧ HasExponentialHeight u ∧
    ∃ C : ℕ, 0 < C ∧ ∀ n, commonDenominator u 0 n ≤ C^(n+1)

/-- An exponential bound for the least common multiple of the integers from
one to `n`, valid also at zero. -/
private theorem lcmUpto_exponential :
    ∃ H : ℕ, 0 < H ∧ ∀ n : ℕ, Nat.lcmUpto n ≤ H^n := by
  let E := Real.exp (Real.log 4 + 4)
  obtain ⟨H,hH⟩ := exists_nat_ge E
  have hHpos : 0 < H := by
    have hr : (0:ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hH
    exact_mod_cast hr
  refine ⟨H,hHpos, fun n => ?_⟩
  have hlog := (Chebyshev.psi_eq_log_lcmUpto n).symm.le.trans
    (Chebyshev.psi_le_const_mul_self (x := (n:ℝ)) (by positivity))
  have hn : (0:ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
  have he : (Nat.lcmUpto n : ℝ) ≤ (H:ℝ)^n := calc
    _ = Real.exp (Real.log (Nat.lcmUpto n)) := (Real.exp_log hn).symm
    _ ≤ Real.exp ((Real.log 4 + 4) * n) := Real.exp_le_exp.mpr hlog
    _ = E^n := by rw [mul_comm,Real.exp_nat_mul]
    _ ≤ (H:ℝ)^n := pow_le_pow_left₀ (Real.exp_pos _).le hH n
  exact_mod_cast he

/-- Finite Fischler–Rivoal denominator grade supplies one exponential bound
for every finite prefix of reduced denominators. -/
theorem HasDenominatorGrade.commonDenominator_exponential {u : ℕ → ℚ} {s : ℕ}
    (hg : HasDenominatorGrade u s) :
    ∃ C : ℕ, 0 < C ∧ ∀ n, commonDenominator u 0 n ≤ C^(n+1) := by
  obtain ⟨b,C,_,hC,hg⟩ := hg
  obtain ⟨H,hH,hbound⟩ := lcmUpto_exponential
  refine ⟨H^(b*s)*C, Nat.mul_pos (pow_pos hH _) hC, fun n => ?_⟩
  have hdiv : commonDenominator u 0 n ∣ Nat.lcmUpto (b*n)^s * C^(n+1) :=
    Finset.lcm_dvd (fun k hk => (hg k).trans <| Nat.mul_dvd_mul
      (pow_dvd_pow_of_dvd (lcmUpto_dvd_of_le (Nat.mul_le_mul_left _ (mem_Icc.mp hk).2)) _)
      (pow_dvd_pow _ (by have := (mem_Icc.mp hk).2; omega)))
  apply (Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)) _)
    (pow_pos hC _)) hdiv).trans
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_left (hbound (b*n)) s).trans
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ hH (by nlinarith)

/-- A rational linear combination in the recurrence range, with arbitrary
finite rational changes, is a G-function once its archimedean and grade
bounds are known. -/
private theorem gFunction_of_combination {m J : ℕ} (P : Fin (m+1) → Polynomial ℚ)
    (hP : ∃ i, P i ≠ 0) (V : ℕ → ℕ → ℚ) (hV : ∀ j ≤ J, CommonBasis.SolvesBackward P (V j))
    (c : ℕ → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * V j n)
    (hheight : HasExponentialHeight (fun n => ∑ j ∈ range (J+1), c j * V j n))
    (hgrade : HasDenominatorGrade (fun n => ∑ j ∈ range (J+1), c j * V j n) (2*J)) :
    IsRationalGFunction u := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have hs' : ∀ᶠ n in atTop, u n = ∑ j : Fin (J+1), c j.val * V j.val n := by
    filter_upwards [hu] with n hn
    rwa [Fin.sum_univ_eq_sum_range (fun j => c j * V j n)]
  refine ⟨dFinite_of_recurrence P hP u (solves_combination P _ (fun j : Fin (J+1) =>
    hV j.val (by have := j.isLt; omega)) _ u hs'), hheight.congr_eventually (hu.mono fun _ hn => hn.symm), ?_⟩
  exact (grade_of_eventually_eq (N := N) (fun n hn => (hN n hn).symm) hgrade).commonDenominator_exponential

/-- The ordinary companion generating functions and all their rational
linear combinations in the recurrence range are rational G-functions. -/
theorem ordinary_gFunction (r J : ℕ) (hJ : 2*J < r) (c : ℕ → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) :
    IsRationalGFunction u := by
  obtain ⟨P,hP,h⟩ := DeformationBridge.ordinary_common_recurrence (r := r) (by omega)
  exact gFunction_of_combination P hP (ordinaryCompanion r) (fun j hj => h j (by omega))
    c u hu (ordinary_combination_height r J c) (ordinary_companion_sum_grade r J c)

/-- The normalized alternating companion combinations in the admissible
range are rational G-functions, including all rational finite changes. -/
theorem alternating_gFunction (r J : ℕ) (hJ : 2*J < r) (c : ℕ → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) :
    IsRationalGFunction u := by
  obtain ⟨P,hP,h⟩ := DeformationBridge.alternating_common_recurrence (r := r) (by omega)
  exact gFunction_of_combination P hP (alternatingCompanion r) (fun j hj => h j (by omega))
    c u hu (alternating_combination_height r J c) (alternating_companion_sum_grade r J c)

/-- G-function membership and exact filtration grade in the ordinary
recurrence range. -/
theorem ordinary_gFunction_exact_grade (r J : ℕ) (hJ : 2*J < r) (c : ℕ → ℚ)
    (hc : c J ≠ 0) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) :
    IsRationalGFunction u ∧ IsLeast {s | HasDenominatorGrade u s} (2*J) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  exact ⟨ordinary_gFunction r J hJ c u hu, ordinary_companion_germ_exact_grade r J (by omega) c hc u hN⟩

/-- G-function membership and exact filtration grade in the alternating
recurrence range. -/
theorem alternating_gFunction_exact_grade (r J : ℕ) (hJ : 2*J+1 < r) (c : ℕ → ℚ)
    (hc : c J ≠ 0) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) :
    IsRationalGFunction u ∧ IsLeast {s | HasDenominatorGrade u s} (2*J) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  exact ⟨alternating_gFunction r J (by omega) c u hu,
    alternating_companion_germ_exact_grade r J hJ c hc u hN⟩

end BinomialPowerSums
