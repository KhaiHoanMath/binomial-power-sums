import BinomialPowerSums.RationalDifferentialOrder
import BinomialPowerSums.SecondaryFranel
import BinomialPowerSums.DifferentialArithmetic
import BinomialPowerSums.DifferentialOrderBound

/-! # Differential order of the cubic Franel generating functions

Franel's second-order operator sends the generating series of an eventual
solution to a polynomial. One further differentiation, with polynomial
coefficients, gives a homogeneous equation of order at most three.
-/

namespace BinomialPowerSums.Franel

open DifferentialEquation DifferentialBound Filter Polynomial
open scoped LaurentSeries RatFunc HahnSeries PowerSeries

noncomputable section

private abbrev deriv := PowerSeries.derivative ℚ

/-- The differential expression in the Euler derivative corresponding to
Franel's recurrence. Its coefficient at degree `n+2` is precisely row `n`. -/
private def cubicResidual (f : Series) : Series :=
  let θ := AperyConstants.euler
  θ (θ f) - PowerSeries.X * (PowerSeries.C 7 * θ (θ f) + PowerSeries.C 7 * θ f + PowerSeries.C 2 * f) -
    PowerSeries.X ^ 2 * (PowerSeries.C 8 * (θ (θ f) + PowerSeries.C 2 * θ f + f))

private theorem coeff_cubicResidual (u : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 2) (cubicResidual (PowerSeries.mk u)) =
      ((n : ℚ) + 2)^2 * u (n + 2) -
      (7 * (n : ℚ)^2 + 21*n + 16) * u (n + 1) - 8 * ((n : ℚ) + 1)^2 * u n := by
  simp only [cubicResidual, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul, map_add, PowerSeries.coeff_C_mul, AperyConstants.coeff_euler,
    PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- A polynomial has a first-order homogeneous differential equation with
nonzero leading coefficient, including when the polynomial is zero. -/
private theorem annihilate_polynomial (R : ℚ[X]) :
    ∃ A B : ℚ[X], A ≠ 0 ∧
      (A : Series) * deriv (R : Series) + (B : Series) * (R : Series) = 0 := by
  by_cases hR : R = 0
  · subst R
    exact ⟨1, 0, one_ne_zero, by simp⟩
  · exact ⟨R, -R.derivative, hR, by rw [PowerSeries.derivative_coe, Polynomial.coe_neg]; ring⟩

/-- Package an explicit third-order polynomial relation over the rational
function field. The series relation is transported into Laurent series. -/
private theorem rational_order_three (a b c d : ℚ[X]) (f : Series) (hd : d ≠ 0)
    (h : (a : Series) * f + (b : Series) * deriv f + (c : Series) * deriv (deriv f) +
      (d : Series) * deriv (deriv (deriv f)) = 0) :
    HasRationalOrderAtMost 3 f := by
  classical
  let P : Fin 4 → ℚ[X] := ![a, b, c, d]
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  let ψ := algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
  refine ⟨fun i => φ (P i), ⟨3, (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr hd⟩, ?_⟩
  have hs : ∑ i : Fin 4, (P i : Series) * (deriv^[i.val]) f = 0 := by
    simpa [P, Fin.sum_univ_four, Function.iterate_succ_apply', add_assoc] using h
  have hcast (i : Fin 4) : (HahnSeries.ofPowerSeries ℤ ℚ) (P i : Series) = ψ (φ (P i)) :=
    RatFunc.coe_coe (P i)
  change ∑ i : Fin 4, ψ (φ (P i)) * (HahnSeries.ofPowerSeries ℤ ℚ) ((deriv^[i.val]) f) = 0
  simpa only [map_sum, map_mul, map_zero, hcast] using
    congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hs

/-- Every rational sequence satisfying the cubic Franel recurrence on a
tail has a generating function of rational differential order at most
three, independently of its finitely many initial coefficients. -/
theorem cubic_differential_order_le_three (u : ℕ → ℚ)
    (hu : ∀ᶠ n : ℕ in atTop, ((n : ℚ) + 2)^2 * u (n + 2) =
      (7 * (n : ℚ)^2 + 21*n + 16) * u (n + 1) + 8 * ((n : ℚ) + 1)^2 * u n) :
    HasRationalOrderAtMost 3 (PowerSeries.mk u) := by
  let f := PowerSeries.mk u
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let R := PowerSeries.trunc (N + 2) (cubicResidual f)
  have hR : cubicResidual f = (R : Series) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [show f = PowerSeries.mk u from rfl, coeff_cubicResidual, hN k (by omega)]
      ring
  let P₀ : ℚ[X] := -C 2*X - C 8*X^2
  let P₁ : ℚ[X] := X - C 14*X^2 - C 24*X^3
  let P₂ : ℚ[X] := X^2 - C 7*X^3 - C 8*X^4
  have hP₂ : P₂ ≠ 0 := by
    intro h
    have hz := congrArg (Polynomial.eval (1 : ℚ)) h
    norm_num [P₂] at hz
  have hexpand : cubicResidual f =
      (P₀ : Series) * f + (P₁ : Series) * deriv f + (P₂ : Series) * deriv (deriv f) := by
    simp [cubicResidual, AperyConstants.euler, P₀, P₁, P₂,
      Derivation.leibniz, smul_eq_mul, map_ofNat PowerSeries.C]
    ring
  obtain ⟨A, B, hA, hkill⟩ := annihilate_polynomial R
  rw [← hR, hexpand] at hkill
  simp only [map_add, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe] at hkill
  apply rational_order_three
    (A*P₀.derivative + B*P₀) (A*(P₀ + P₁.derivative) + B*P₁)
    (A*(P₁ + P₂.derivative) + B*P₂) (A*P₂) f (mul_ne_zero hA hP₂)
  simp only [Polynomial.coe_add, Polynomial.coe_mul]
  linear_combination hkill

end

end BinomialPowerSums.Franel

namespace BinomialPowerSums.Franel

open Filter Finset Companions DifferentialBound

private abbrev cubicStep (u : ℕ → ℚ) (n : ℕ) : Prop :=
  ((n : ℚ) + 2)^2 * u (n + 2) =
    (7 * (n : ℚ)^2 + 21 * n + 16) * u (n + 1) + 8 * ((n : ℚ) + 1)^2 * u n

/-- The trailing coefficient is nonzero at every forward index, so a
solution on a tail extends back to index zero. -/
private theorem cubic_extend {N : ℕ} (u : ℕ → ℚ) (hu : ∀ n ≥ N, cubicStep u n) :
    ∃ v : ℕ → ℚ, (∀ n, cubicStep v n) ∧ u =ᶠ[atTop] v := by
  induction N generalizing u with
  | zero => exact ⟨u, fun n ↦ hu n (Nat.zero_le _), Filter.EventuallyEq.rfl⟩
  | succ N ih =>
    let lead := ((N : ℚ) + 2)^2
    let mid := 7 * (N : ℚ)^2 + 21 * N + 16
    let trail := 8 * ((N : ℚ) + 1)^2
    have ht : trail ≠ 0 := by dsimp [trail]; positivity
    let v := fun k ↦ if k = N then
      (lead * u (N + 2) - mid * u (N + 1)) / trail else u k
    have htail (k : ℕ) (hk : N < k) : v k = u k := if_neg (Nat.ne_of_gt hk)
    have hv (n : ℕ) (hn : N ≤ n) : cubicStep v n := by
      rcases eq_or_lt_of_le hn with h | h
      · subst n
        change lead * v (N + 2) = mid * v (N + 1) + trail * v N
        rw [htail _ (by omega), htail _ (by omega)]
        rw [show v N = (lead * u (N + 2) - mid * u (N + 1)) / trail from if_pos rfl,
          mul_comm trail _, div_mul_cancel₀ _ ht]
        ring
      · unfold cubicStep
        rw [htail _ (by omega), htail _ (by omega), htail _ h]
        exact hu n h
    obtain ⟨s, hs, hvs⟩ := ih v hv
    have huv : u =ᶠ[atTop] v := (eventually_gt_atTop N).mono fun k hk ↦ (htail k hk).symm
    exact ⟨s, hs, huv.trans hvs⟩

/-- Remark 9.3. Every rational representative of a cubic Franel germ
outside the line generated by the ordinary binomial sum has least
differential order three over the rational function field. -/
theorem cubic_least_differential_order (u : ℕ → ℚ)
    (hu : ∀ᶠ n : ℕ in atTop, ((n : ℚ) + 2)^2 * u (n + 2) =
      (7 * (n : ℚ)^2 + 21 * n + 16) * u (n + 1) + 8 * ((n : ℚ) + 1)^2 * u n)
    (hn : ¬∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (ordinary 3 n : ℚ)) :
    IsLeast {μ | HasRationalOrderAtMost μ (PowerSeries.mk u)} 3 := by
  refine ⟨cubic_differential_order_le_three u hu, ?_⟩
  intro μ hop
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  obtain ⟨v, hv, huv⟩ := cubic_extend u (N := N) hN
  let b := v 1 - 2 * v 0
  have hcomb (n : ℕ) : v n = v 0 * (ordinary 3 n : ℚ) + b * secondary n :=
    solution_formula v hv n
  have hb : b ≠ 0 := by
    intro hz
    exact hn ⟨v 0, huv.mono fun n h ↦ h.trans (by simpa [hz] using hcomb n)⟩
  let c := fun j : ℕ ↦ if j = 0 then v 0 else b / 12
  have hc : c 1 ≠ 0 := by simpa [c] using div_ne_zero hb (by norm_num : (12 : ℚ) ≠ 0)
  have he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (1 + 1), c j * ordinaryCompanion 3 j n := by
    filter_upwards [huv] with n h
    rw [h, hcomb n]
    simp [c, secondary, sum_range_succ]
    ring
  have hs : ¬∃ a : ℚ, ∀ n, u n = a * (ordinary 3 n : ℚ) :=
    fun ⟨a, ha⟩ ↦ hn ⟨a, Eventually.of_forall ha⟩
  exact ordinary_order_bound u (fun n ↦ (ordinary 3 n : ℚ)) (by decide : 0 < 2)
    (by simp) hs (ordinary_prime_window 2 1 (by decide) c hc u he)
    (ordinary_shifted_tracks 2 1 c hc u he) (HasRationalOrderAtMost.to_polynomial hop)

end BinomialPowerSums.Franel
