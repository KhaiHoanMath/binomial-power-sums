import BinomialPowerSums.OrdinaryCriticalConcentration
import BinomialPowerSums.OrdinaryCriticalLimit
import Mathlib.Topology.Order.IntermediateValue

/-!
# A weighted moment test at the reciprocal endpoint

Multiplication by X−1/b sends the moment weight to (1−f/b) times
itself, up to an initial term. Even after any number of such shifts,
the endpoint forces a zero of every leading differential coefficient.
-/

namespace BinomialPowerSums.Moment

open Polynomial Filter Topology MeasureTheory
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 800000

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
  {b : ℝ} (g : Ω → ℝ) {u : ℕ → ℂ}

omit [Measure.IsOpenPosMeasure μ] in
theorem weighted_coeff (hb : b ≠ 0) (hg : Continuous g)
    (hu : ∀ n, u n = ((∫ x, (b*g x)^n ∂μ : ℝ) : ℂ)) (m n : ℕ) :
    PowerSeries.coeff (n+m)
      (((X-C (b:ℂ)⁻¹ : ℂ[X]) : ℂ⟦X⟧)^m * PowerSeries.mk u) =
      ((b^n * ∫ x, (1-g x)^m * g x^n ∂μ : ℝ) : ℂ) := by
  induction m generalizing n with
  | zero => simp [hu,mul_pow,integral_const_mul]
  | succ m ih =>
    let F : ℂ⟦X⟧ := ((X-C (b:ℂ)⁻¹ : ℂ[X]) : ℂ⟦X⟧)^m * PowerSeries.mk u
    have he : PowerSeries.coeff (n+(m+1))
        ((((X-C (b:ℂ)⁻¹ : ℂ[X]) : ℂ⟦X⟧)^(m+1)) * PowerSeries.mk u) =
        PowerSeries.coeff (n+m) F - (b:ℂ)⁻¹ * PowerSeries.coeff (n+1+m) F := by
      rw [pow_succ',mul_assoc]
      change PowerSeries.coeff _ (_ * F) = _
      rw [Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C,sub_mul,map_sub,
        ← Nat.add_assoc,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul]
      rw [show n+m+1=n+1+m by omega]
    rw [he]
    unfold F
    rw [ih,ih]
    have hsub (x) : (1-g x)^(m+1) * g x^n =
        (1-g x)^m * g x^n - (1-g x)^m * g x^(n+1) := by
      rw [pow_succ,pow_succ]
      ring
    have hint (i : ℕ) : Integrable (fun x => (1-g x)^m * g x^i) μ :=
      (((continuous_const.sub hg).pow m).mul (hg.pow i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [hsub]
    rw [integral_sub (hint _) (hint _)]
    push_cast
    have hn : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    rw [pow_succ]
    field_simp

variable [PreconnectedSpace Ω]

theorem weighted_endpoint (hb : 0 < b) (hg : Continuous g)
    (hu : ∀ n, u n = ((∫ x, (b*g x)^n ∂μ : ℝ) : ℂ))
    (hg1 : ∀ x, g x ≤ 1) (hmin : ∃ a : ℝ, a < 1 ∧ ∀ x, -a ≤ g x)
    (hlo : ∃ x, g x < 1) (hhi : ∃ x, g x = 1)
    (m d : ℕ) (p : Fin (d+1) → ℂ[X])
    (hp : ∑ i,(p i : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[i.val]
      (((X-C (b:ℂ)⁻¹ : ℂ[X]) : ℂ⟦X⟧)^m * PowerSeries.mk u) = 0) :
    (p (Fin.last d)).eval (b:ℂ)⁻¹ = 0 := by
  let w (x : Ω) := (1-g x)^m
  have hw : Continuous w := (continuous_const.sub hg).pow m
  have hw0 (x) : 0 ≤ w x := pow_nonneg (sub_nonneg.mpr (hg1 x)) _
  have hw' (t : ℝ) (ht : t < 1) : ∃ x, t < g x ∧ 0 < w x := by
    obtain ⟨a,ha⟩ := hlo
    obtain ⟨c,hc⟩ := hhi
    obtain ⟨v,hv,hv'⟩ := exists_between (max_lt ha ht)
    obtain ⟨x,hx⟩ := intermediate_value_univ a c hg
      (show v ∈ Set.Icc (g a) (g c) from ⟨(le_max_left _ _).trans hv.le,hc ▸ hv'.le⟩)
    refine ⟨x,(le_max_right _ _).trans_lt (hv.trans_eq hx.symm),?_⟩
    exact pow_pos (sub_pos.mpr (hx.trans_lt hv')) _
  have ha : Tendsto (fun n : ℕ => 2*n + m) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i+m; omega) tendsto_id
  refine leading_zero_of_shift_limits ha ?_ (Complex.ofReal_ne_zero.mpr hb.ne') p hp
  intro j
  have hs := (weighted_even_shift μ g w hg hw hw0 hg1 hmin hw' j).const_mul (b^j)
  rw [mul_one] at hs
  have hh := hs.ofReal
  rw [Complex.ofReal_pow] at hh
  apply hh.congr'
  filter_upwards with n
  rw [show 2*n+m+j = 2*n+j+m by omega,weighted_coeff μ g hb.ne' hg hu,
    weighted_coeff μ g hb.ne' hg hu,← Complex.ofReal_div,pow_add]
  congr 1
  unfold w
  rw [mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hb.ne'),mul_div_assoc]

end
end BinomialPowerSums.Moment
