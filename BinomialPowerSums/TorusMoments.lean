import BinomialPowerSums.Basic
import BinomialPowerSums.CriticalPoints
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi

/-! # Binomial power sums as moments of the real torus symbols

The one-dimensional Fourier coefficient extracts the binomial coefficient in
`(1+z)^n`. Taking the product Haar measure raises this coefficient to the
number of coordinates, and the last binomial expansion gives the moment.
The real pushforwards under `P` and `R = Q²` are probability measures. Their
moments recover the two sequences, and the square representation gives strict
positivity of every alternating sum for `r ≥ 2`.
-/

namespace BinomialPowerSums.TorusSymbol

open AddCircle MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Angular coordinates on the real torus, in turns. -/
def circleCoord (t : UnitAddCircle) : ℂ := fourier 1 t

private instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- The normalized product Haar measure on the torus. -/
def torusHaar (ι : Type*) [Fintype ι] : Measure (ι → UnitAddCircle) :=
  Measure.pi fun _ ↦ haarAddCircle

@[fun_prop] private theorem circleCoord_continuous : Continuous circleCoord := (fourier 1).continuous

private theorem coord_pow (k : ℕ) (x : UnitAddCircle) : circleCoord x ^ k = fourier (k:ℤ) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]; rfl

private theorem coord_pow_inv (k : ℕ) (x : UnitAddCircle) :
    (circleCoord x ^ k)⁻¹ = fourier (-(k:ℤ)) x := by
  apply inv_eq_of_mul_eq_one_right
  rw [coord_pow, ← fourier_add, add_neg_cancel, fourier_zero]

private theorem circleCoord_ne_zero (x : UnitAddCircle) : circleCoord x ≠ 0 :=
  Circle.coe_ne_zero _

/-- Fourier extraction of a single binomial coefficient on the circle. -/
theorem binomial_fourier (n k : ℕ) (hk : k ≤ n) :
    (∫ x : UnitAddCircle, ((1+circleCoord x)^n / circleCoord x^k) ∂haarAddCircle) =
      (n.choose k : ℂ) := by
  let f := fun j : ℕ ↦ fun x : UnitAddCircle ↦ (n.choose j : ℂ) * fourier (j:ℤ) x
  have hs : (fun x : UnitAddCircle ↦ (1+circleCoord x)^n) = ∑ j ∈ range (n+1), f j := by
    funext x
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Finset.sum_apply, f, ← coord_pow]
    apply sum_congr rfl
    intro j _
    ring
  have hcoeff := congrFun (fourierCoeff.sum (range (n+1)) f (fun j _ ↦
    ((continuous_const.mul (fourier (j:ℤ)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)))) (k:ℤ)
  rw [← hs] at hcoeff
  calc
    _ = fourierCoeff (fun x : UnitAddCircle ↦ (1+circleCoord x)^n) k := by
      unfold fourierCoeff
      apply integral_congr_ae
      filter_upwards with x
      rw [div_eq_mul_inv, coord_pow_inv, smul_eq_mul, mul_comm]
    _ = ∑ j ∈ range (n+1), (n.choose j : ℂ) * (Pi.single (M := fun _ : ℤ ↦ ℂ) (j:ℤ) (1:ℂ) (k:ℤ)) := by
      simpa only [Finset.sum_apply, f, fourierCoeff.const_mul, fourierCoeff_fourier] using hcoeff
    _ = _ := by
      rw [sum_eq_single k]
      · simp
      · intro j hj hjk
        simp [Pi.single_eq_of_ne (by exact_mod_cast Ne.symm hjk : (k:ℤ) ≠ (j:ℤ))]
      · simp [hk]

variable {ι : Type*} [Fintype ι]

instance : IsProbabilityMeasure (torusHaar ι) := by unfold torusHaar; infer_instance

/-- The signed symbol to any power integrated against normalized Haar measure.
The formula holds for an arbitrary complex coefficient on the inverse monomial. -/
theorem integral_symbol_pow (s : ℂ) (n : ℕ) :
    (∫ x : ι → UnitAddCircle, symbol s (circleCoord ∘ x)^n ∂torusHaar ι) =
      ∑ k ∈ range (n+1), s^k * (n.choose k : ℂ)^(Fintype.card ι+1) := by
  classical
  let f := fun k : ℕ ↦ fun x : ι → UnitAddCircle ↦ ∏ i, ((1+circleCoord (x i))^n / circleCoord (x i)^k)
  have hf (k : ℕ) : Continuous (f k) := by
    unfold f
    apply continuous_finsetProd
    intro i _
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun x ↦ pow_ne_zero _ (circleCoord_ne_zero _)
  have he (x : ι → UnitAddCircle) : symbol s (circleCoord ∘ x)^n =
      ∑ k ∈ range (n+1), (s^k * (n.choose k : ℂ)) * f k x := by
    unfold symbol
    rw [mul_pow, add_comm 1, add_pow, mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [Function.comp_apply, one_pow, mul_one, div_pow, f, prod_div_distrib, prod_pow]
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k hk
    rw [integral_const_mul, show (∫ x, f k x ∂torusHaar ι) =
      (∫ x : UnitAddCircle, (1+circleCoord x)^n / circleCoord x^k ∂haarAddCircle)^(Fintype.card ι) from
      integral_fintype_prod_eq_pow (ι := ι) (μ := haarAddCircle)
        (fun x : UnitAddCircle ↦ (1+circleCoord x)^n / circleCoord x^k), binomial_fourier n k (mem_range_succ_iff.mp hk), pow_succ]
    ring
  · intro k _
    exact ((continuous_const.mul (hf k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem ordinary_torus_moment (n : ℕ) :
    (∫ x : ι → UnitAddCircle, symbol 1 (circleCoord ∘ x)^n ∂torusHaar ι) =
      (ordinary (Fintype.card ι+1) n : ℂ) := by
  simp [integral_symbol_pow, ordinary]

theorem alternating_torus_moment (n : ℕ) :
    (∫ x : ι → UnitAddCircle, alternatingSymbol (circleCoord ∘ x)^n ∂torusHaar ι) =
      (alternating (Fintype.card ι+1) n : ℂ) := by
  have h (x : ι → UnitAddCircle) : alternatingSymbol (circleCoord ∘ x)^n =
      (-1 : ℂ)^n * symbol (-1) (circleCoord ∘ x)^(2*n) := by
    rw [alternatingSymbol, ← neg_one_mul (symbol (-1) (circleCoord ∘ x)^2), mul_pow, ← pow_mul]
  simp only [h, integral_const_mul, integral_symbol_pow, alternating, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_sum, Int.cast_natCast]

/-- The product `A = ∏ (1+zᵢ)` on the real torus. -/
def torusProduct (x : ι → UnitAddCircle) : ℂ := ∏ i, (1 + circleCoord (x i))

@[fun_prop] theorem continuous_torusProduct : Continuous (torusProduct (ι := ι)) := by
  unfold torusProduct
  fun_prop

private theorem symbol_eq_product_conj (s : ℂ) (x : ι → UnitAddCircle) :
    symbol s (circleCoord ∘ x) = torusProduct x + s * conj (torusProduct x) := by
  have h (i : ι) : (1 + circleCoord (x i)) / circleCoord (x i) =
      conj (1 + circleCoord (x i)) := by
    rw [map_add, map_one, add_div, div_self (circleCoord_ne_zero _), one_div,
      Complex.inv_eq_conj (show ‖circleCoord (x i)‖ = 1 from Circle.norm_coe _), add_comm]
  have hprod : torusProduct x / (∏ i, circleCoord (x i)) = conj (torusProduct x) := by
    simp only [torusProduct, ← prod_div_distrib, h, map_prod]
  unfold symbol
  change torusProduct x * (1 + s / (∏ i, circleCoord (x i))) = _
  rw [← hprod]
  ring

/-- `P` on the real torus equals twice the real part of `A`. -/
theorem ordinary_symbol_real (x : ι → UnitAddCircle) :
    symbol 1 (circleCoord ∘ x) = (2 * (torusProduct x).re : ℝ) := by
  rw [symbol_eq_product_conj, one_mul, Complex.add_conj]

/-- `R = Q²` on the real torus is the square of twice the imaginary part of `A`. -/
theorem alternating_symbol_real (x : ι → UnitAddCircle) :
    alternatingSymbol (circleCoord ∘ x) = ((2 * (torusProduct x).im)^2 : ℝ) := by
  rw [alternatingSymbol, symbol_eq_product_conj, neg_one_mul, ← sub_eq_add_neg, Complex.sub_conj,
    mul_pow, Complex.I_sq, mul_neg_one, neg_neg, Complex.ofReal_pow]

/-- Pushforward Haar probability measures under `P` and `R = Q²`, respectively. -/
def ordinaryMeasure (ι : Type*) [Fintype ι] : Measure ℝ :=
  (torusHaar ι).map fun x ↦ 2 * (torusProduct x).re

def alternatingMeasure (ι : Type*) [Fintype ι] : Measure ℝ :=
  (torusHaar ι).map fun x ↦ (2 * (torusProduct x).im)^2

instance : Measure.IsOpenPosMeasure (torusHaar ι) := by unfold torusHaar; infer_instance

instance : IsProbabilityMeasure (ordinaryMeasure ι) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance : IsProbabilityMeasure (alternatingMeasure ι) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

/-- The ordinary binomial sums are the moments of the pushforward under `P`. -/
theorem ordinary_pushforward_moment (n : ℕ) :
    (∫ t : ℝ, t^n ∂ordinaryMeasure ι) = ordinary (Fintype.card ι+1) n := by
  rw [ordinaryMeasure, integral_map (by fun_prop) (by fun_prop)]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [← ordinary_symbol_real, Complex.ofReal_pow, Complex.ofReal_natCast] using
    (ordinary_torus_moment (ι := ι) n)

/-- The alternating sums are the moments of the pushforward under `R = Q²`. -/
theorem alternating_pushforward_moment (n : ℕ) :
    (∫ t : ℝ, t^n ∂alternatingMeasure ι) = alternating (Fintype.card ι+1) n := by
  rw [alternatingMeasure, integral_map (by fun_prop) (by fun_prop)]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [alternating_symbol_real, Complex.ofReal_pow, Complex.ofReal_intCast] using
    (alternating_torus_moment (ι := ι) n)

/-- The normalized alternating binomial sum is positive for every row. -/
theorem alternating_pos {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : 0 < alternating r n := by
  let d := r-1
  let f := fun x : Fin d → UnitAddCircle ↦ (2 * (torusProduct x).im)^2
  have hd : Fintype.card (Fin d) + 1 = r := by simp [d]; omega
  have hm (m : ℕ) : (∫ x, (f x)^m ∂torusHaar (Fin d)) = alternating r m := by
    have h := alternating_pushforward_moment (ι := Fin d) m
    rwa [alternatingMeasure, integral_map (by fun_prop) (by fun_prop), hd] at h
  have hpos : 0 < alternating r 1 := by
    have h2 : 2^2 ≤ (2:ℤ)^r := pow_le_pow_right₀ (by norm_num) hr
    simp [alternating, sum_range_succ]
    omega
  have hx : ∃ x, f x ≠ 0 := by
    by_contra! hz
    have h1 := hm 1
    simp only [hz, zero_pow one_ne_zero, integral_zero] at h1
    exact (ne_of_gt hpos) (by exact_mod_cast h1.symm)
  obtain ⟨x,hx⟩ := hx
  have hcont : Continuous (fun x ↦ (f x)^n) := by dsimp [f]; fun_prop
  have hp : 0 < ∫ x, (f x)^n ∂torusHaar (Fin d) :=
    integral_pos_of_integrable_nonneg_nonzero hcont
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ ↦ pow_nonneg (sq_nonneg _) _) (pow_ne_zero _ hx)
  rw [hm] at hp
  exact_mod_cast hp

end
end BinomialPowerSums.TorusSymbol
