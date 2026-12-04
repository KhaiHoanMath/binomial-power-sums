import BinomialPowerSums.MomentIdentity
import BinomialPowerSums.TorusMoments
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.Polynomial

/-! # Recurrences and the compactly supported torus measures

The support of each pushforward is exactly the range of its real torus symbol.
A polynomial recurrence of either sequence is equivalent to an integral
identity on every polynomial multiple of `X^N`, with complex coefficients.
-/

namespace BinomialPowerSums.TorusSymbol

open MeasureTheory Polynomial Set
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem support_torus_map {φ : (ι → UnitAddCircle) → ℝ} (hc : Continuous φ) :
    ((torusHaar ι).map φ).support = range φ := by
  have hk := isCompact_range hc
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hk.isClosed
    exact (mem_ae_map_iff hc.aemeasurable hk.measurableSet).mpr (Filter.Eventually.of_forall fun x ↦ ⟨x,rfl⟩)
  · rintro _ ⟨x,rfl⟩
    rw [(nhds_basis_opens (φ x)).mem_measureSupport]
    rintro U ⟨hx,hU⟩
    rw [Measure.map_apply hc.measurable hU.measurableSet]
    exact (hU.preimage hc).measure_pos _ ⟨x,hx⟩

/-- The ordinary pushforward is supported precisely on the range of `P`. -/
theorem ordinaryMeasure_support : (ordinaryMeasure ι).support =
    range (fun x : ι → UnitAddCircle ↦ 2 * (torusProduct x).re) :=
  support_torus_map (by fun_prop)

/-- The alternating pushforward is supported precisely on the range of `R`. -/
theorem alternatingMeasure_support : (alternatingMeasure ι).support =
    range (fun x : ι → UnitAddCircle ↦ (2 * (torusProduct x).im)^2) :=
  support_torus_map (by fun_prop)

theorem ordinaryMeasure_compact : IsCompact (ordinaryMeasure ι).support := by
  rw [ordinaryMeasure_support]; exact isCompact_range (by fun_prop)

theorem alternatingMeasure_compact : IsCompact (alternatingMeasure ι).support := by
  rw [alternatingMeasure_support]; exact isCompact_range (by fun_prop)

theorem alternatingMeasure_nonnegative : (alternatingMeasure ι).support ⊆ Ici 0 := by
  rw [alternatingMeasure_support]
  rintro _ ⟨x,rfl⟩
  exact sq_nonneg (2 * (torusProduct x).im)

private theorem eval_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    (q : ℂ[X]) : Integrable (fun t : ℝ ↦ q.eval (t : ℂ)) μ := by
  have hc : Continuous (fun t : ℝ ↦ q.eval (t:ℂ)) := by fun_prop
  have hi := hc.continuousOn.integrableOn_compact (μ := μ) hμ
  change Integrable _ (μ.restrict μ.support) at hi
  rwa [Measure.restrict_eq_self_of_ae_mem (s := μ.support) (Measure.support_mem_ae (μ := μ))] at hi

/-- Integration of complex test polynomials against a compactly supported finite measure. -/
def polynomialIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    ℂ[X] →ₗ[ℂ] ℂ where
  toFun q := ∫ t : ℝ, q.eval (t : ℂ) ∂μ
  map_add' a b := by simp only [eval_add, integral_add (eval_integrable μ hμ a) (eval_integrable μ hμ b)]
  map_smul' c a := by simp [eval_smul, smul_eq_mul, integral_const_mul]

private theorem integral_monomial (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    (n : ℕ) : polynomialIntegral μ hμ (X^n) = ((∫ t : ℝ, t^n ∂μ : ℝ) : ℂ) := by
  change (∫ t : ℝ, (X^n : ℂ[X]).eval (t:ℂ) ∂μ) = _
  simp only [eval_pow, eval_X, ← Complex.ofReal_pow, integral_complex_ofReal]

/-- Integral form of any eventual ordinary recurrence, including its converse. -/
theorem ordinary_recurrence_iff_integral {M N : ℕ} (p : Fin (M+1) → ℂ[X]) :
    (∀ n ≥ N, ∑ j, (p j).eval (n:ℂ) * (ordinary (Fintype.card ι+1) (n+j.val):ℂ) = 0) ↔
      ∀ q : ℂ[X], (∫ t : ℝ, (Moment.testOperator p (X^N * q)).eval (t:ℂ) ∂ordinaryMeasure ι) = 0 := by
  have h := Moment.recurrence_iff_annihilates_tail (N := N) p
    (polynomialIntegral (ordinaryMeasure ι) ordinaryMeasure_compact)
  simp only [integral_monomial, ordinary_pushforward_moment, Complex.ofReal_natCast] at h
  exact h

/-- Integral form of any eventual alternating recurrence, including its converse. -/
theorem alternating_recurrence_iff_integral {M N : ℕ} (p : Fin (M+1) → ℂ[X]) :
    (∀ n ≥ N, ∑ j, (p j).eval (n:ℂ) * (alternating (Fintype.card ι+1) (n+j.val):ℂ) = 0) ↔
      ∀ q : ℂ[X], (∫ t : ℝ, (Moment.testOperator p (X^N * q)).eval (t:ℂ) ∂alternatingMeasure ι) = 0 := by
  have h := Moment.recurrence_iff_annihilates_tail (N := N) p
    (polynomialIntegral (alternatingMeasure ι) alternatingMeasure_compact)
  simp only [integral_monomial, alternating_pushforward_moment, Complex.ofReal_intCast] at h
  exact h

end
end BinomialPowerSums.TorusSymbol
