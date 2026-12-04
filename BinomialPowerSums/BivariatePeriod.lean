import BinomialPowerSums.TorusMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The bivariate rational torus period for binomial powers

Grouping the convergent two-variable series by total degree identifies its sum
with the integral of a rational function over the unit torus. -/

namespace BinomialPowerSums.TorusSymbol

open Finset MeasureTheory AddCircle Complex
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The moduli of the elementary torus products are bounded by a power of two. -/
theorem norm_torusProduct_le (z : ι → UnitAddCircle) : ‖torusProduct z‖ ≤ 2^(Fintype.card ι) := by
  rw [torusProduct,norm_prod]
  calc
    _ ≤ ∏ _ : ι, (2:ℝ) := by
      apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
      intro i _
      have hz : ‖circleCoord (z i)‖ = 1 := Circle.norm_coe _
      simpa [hz, one_add_one_eq_two] using (norm_add_le (1:ℂ) (circleCoord (z i)))
    _ = _ := by simp

/-- The mixed moments give the powers of individual binomial coefficients. -/
theorem integral_torusProduct_mixed (a b : ℕ) :
    (∫ z : ι → UnitAddCircle, torusProduct z ^ a * conj (torusProduct z) ^ b ∂torusHaar ι) =
      ((a+b).choose b : ℂ)^(Fintype.card ι) := by
  have h (x : UnitAddCircle) : (1+circleCoord x)^a * conj (1+circleCoord x)^b =
      (1+circleCoord x)^(a+b)/circleCoord x^b := by
    have hz : circleCoord x ≠ 0 := Circle.coe_ne_zero _
    have hc : conj (1+circleCoord x) = (1+circleCoord x)/circleCoord x := by
      rw [map_add, map_one, add_div, div_self hz, one_div,
        Complex.inv_eq_conj (show ‖circleCoord x‖ = 1 from Circle.norm_coe _),add_comm]
    rw [hc,div_pow,pow_add,mul_div_assoc]
  have he (z : ι → UnitAddCircle) : torusProduct z^a * conj (torusProduct z)^b =
      ∏ i, (1+circleCoord (z i))^(a+b) / circleCoord (z i)^b := by
    unfold torusProduct
    rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← prod_mul_distrib]
    exact prod_congr rfl (fun i _ ↦ h (z i))
  simp_rw [he]
  rw [torusHaar,integral_fintype_prod_eq_pow (f := fun x : UnitAddCircle ↦ (1+circleCoord x)^(a+b)/circleCoord x^b),binomial_fourier _ _ (by omega)]

/-- The homogeneous part of the bivariate generating series equals a torus moment. -/
theorem integral_bivariate_pow (x y : ℂ) (n : ℕ) :
    (∫ z : ι → UnitAddCircle, (x*torusProduct z + y*conj (torusProduct z))^n ∂torusHaar ι) =
      ∑ k ∈ range (n+1), (n.choose k:ℂ)^(Fintype.card ι+1) * x^(n-k) * y^k := by
  have he (z : ι → UnitAddCircle) : (x*torusProduct z+y*conj (torusProduct z))^n =
      ∑ k ∈ range (n+1), ((n.choose k:ℂ)*x^(n-k)*y^k) *
        (torusProduct z^(n-k)*conj (torusProduct z)^k) := by
    rw [add_comm,add_pow]
    apply sum_congr rfl; intro k _
    rw [mul_pow,mul_pow]
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k hk
    rw [integral_const_mul,integral_torusProduct_mixed,Nat.sub_add_cancel (mem_range_succ_iff.mp hk),pow_succ]
    ring
  · intro k _
    exact (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Rational-period identity on its explicit complex neighborhood of convergence.
The sum is grouped by the total bidegree. -/
theorem bivariate_rational_period (x y : ℂ) (h : (2:ℝ)^(Fintype.card ι)*(‖x‖+‖y‖) < 1) :
    (∫ z : ι → UnitAddCircle, (1 - x*torusProduct z - y*conj (torusProduct z))⁻¹ ∂torusHaar ι) =
      ∑' n : ℕ, ∑ k ∈ range (n+1), (n.choose k : ℂ)^(Fintype.card ι+1) * x^(n-k) * y^k := by
  let t (z : ι → UnitAddCircle) := x*torusProduct z + y*conj (torusProduct z)
  let R := (2:ℝ)^(Fintype.card ι)*(‖x‖+‖y‖)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ht (z : ι → UnitAddCircle) : ‖t z‖ ≤ R := by
    calc
      _ ≤ ‖x*torusProduct z‖+‖y*conj (torusProduct z)‖ := norm_add_le .. 
      _ = ‖x‖*‖torusProduct z‖+‖y‖*‖torusProduct z‖ := by simp
      _ ≤ ‖x‖*2^(Fintype.card ι)+‖y‖*2^(Fintype.card ι) := by gcongr <;> exact norm_torusProduct_le z
      _ = _ := by dsimp [R]; ring
  have hI (n : ℕ) : Integrable (fun z ↦ t z^n) (torusHaar ι) :=
    (show Continuous (fun z ↦ t z^n) by dsimp [t]; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS : Summable (fun n : ℕ ↦ ∫ z, ‖t z^n‖ ∂torusHaar ι) := by
    apply Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) _ (summable_geometric_of_lt_one hR h)
    intro n
    have B : ∀ z, ‖t z^n‖ ≤ R^n := fun z ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ht z) _
    simpa using integral_mono (hI n).norm (integrable_const (R^n)) B
  rw [show (fun n : ℕ ↦ ∑ k ∈ range (n+1), (n.choose k:ℂ)^(Fintype.card ι+1)*x^(n-k)*y^k) =
      (fun n ↦ ∫ z, t z^n ∂torusHaar ι) from funext (fun n ↦ (integral_bivariate_pow x y n).symm)]
  rw [integral_tsum_of_summable_integral_norm hI hS]
  apply integral_congr_ae
  filter_upwards with z
  rw [tsum_geometric_of_norm_lt_one ((ht z).trans_lt h)]
  congr 1
  dsimp [t]
  ring

end
end BinomialPowerSums.TorusSymbol
