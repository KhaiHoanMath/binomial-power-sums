import BinomialPowerSums.SignedFreedomAnalytic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lower bounds from an interval of moment values

Suppose the image of the interior of a compact integration domain under
a continuous function `f` contains `(c, α)`, with `c > 0`. If the corrected
integrand is everywhere nonnegative and dominates `g(t) t^n` on that
interval for a continuous positive `g`, then its integral cannot be
`O(c^n)`. A single open set on which `t > b > c` and `g(t) > δ > 0`
suffices for all `n`.
-/

namespace BinomialPowerSums.SignedFreedom

open Set Filter MeasureTheory Topology

theorem endpoint_nonneg {α c : ℝ} (hα : c < α) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Ioi c)) (hp : ∀ t : ℝ, c < t → t < α → 0 < g t) :
    0 ≤ g α := by
  have ht : Tendsto g (𝓝[<] α) (𝓝 (g α)) :=
    (hg.continuousAt (Ioi_mem_nhds hα)).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hα),
    self_mem_nhdsWithin] with t htc htα
  exact (hp t htc htα).le

/-- An integral with a lower bound of moment type on an interval of
values strictly above `c` cannot have growth bounded by `M c^n`. -/
theorem integral_obstruction {d : ℕ} {S : Set (Fin d → ℝ)} (hS : IsCompact S)
    (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) {α c : ℝ} (hc : 0 < c) (hα : c < α)
    (hpt : ∀ t : ℝ, c < t → t < α → ∃ x ∈ interior S, f x = t)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Ioi c))
    (hp : ∀ t : ℝ, c < t → t < α → 0 < g t)
    (p : ℕ → ℝ → ℝ) (hcont : ∀ n, Continuous (p n)) {L M : ℝ}
    (hlo : ∀ n x, x ∈ S → 0 ≤ p n (f x) + L*c^n)
    (hmain : ∀ n t, c < t → t < α → g t * t^n ≤ p n t + L*c^n)
    (hhi : ∀ n : ℕ, (∫ x in S, p n (f x)) ≤ M*c^n) : False := by
  obtain ⟨b,hcb,hbα⟩ := exists_between hα
  have hb := hc.trans hcb
  obtain ⟨t,hbt,htα⟩ := exists_between hbα
  obtain ⟨x,hx,rfl⟩ := hpt t (hcb.trans hbt) htα
  obtain ⟨δ,hδ,hδg⟩ := exists_between (hp _ (hcb.trans hbt) htα)
  have hgf : ContinuousAt (g ∘ f) x :=
    (hg.continuousAt (Ioi_mem_nhds (hcb.trans hbt))).comp hf.continuousAt
  have hloc : ∀ᶠ y in 𝓝 x, y ∈ S ∧ b < f y ∧ f y < α ∧ δ < g (f y) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx,
      hf.continuousAt.eventually (eventually_gt_nhds hbt),
      hf.continuousAt.eventually (eventually_lt_nhds htα),
      hgf.eventually (eventually_gt_nhds hδg)] with y hy hby hya hδy
    exact ⟨hy,hby,hya,hδy⟩
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp hloc
  have hVS : V ⊆ S := fun _ hy => (hV hy).1
  have hVlt : volume V < ⊤ := (measure_mono hVS).trans_lt hS.measure_lt_top
  have hVpos : 0 < volume.real V :=
    ENNReal.toReal_pos (hVo.measure_pos volume ⟨x,hxV⟩).ne' hVlt.ne
  have hlower (n : ℕ) :
      volume.real V * δ * b^n ≤ (M + volume.real S * L) * c^n := by
    have hI : IntegrableOn (fun y => p n (f y)) S :=
      ((hcont n).comp hf).continuousOn.integrableOn_compact hS
    have hC : IntegrableOn (fun _ => L*c^n) S := integrableOn_const hS.measure_lt_top.ne
    have hIC : IntegrableOn (fun y => p n (f y) + L*c^n) S := hI.add hC
    have hpos : 0 ≤ᵐ[volume.restrict S] (fun y => p n (f y) + L*c^n) := by
      filter_upwards [ae_restrict_mem hS.measurableSet] with y hy using hlo n y hy
    have hmono := setIntegral_mono_set hIC hpos (Eventually.of_forall hVS)
    have hl := setIntegral_mono_on (integrableOn_const (C := δ*b^n) hVlt.ne)
      (hIC.mono_set hVS) hVo.measurableSet (fun y hy => by
        obtain ⟨_,hby,hyα,hδy⟩ := hV hy
        exact (mul_le_mul hδy.le (pow_le_pow_left₀ hb.le hby.le n) (pow_nonneg hb.le n)
          (hδ.trans hδy).le).trans (hmain n _ (hcb.trans hby) hyα))
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc] at hl
    rw [integral_add hI hC,setIntegral_const, smul_eq_mul] at hmono
    rw [add_mul, mul_assoc (volume.real S)]
    exact hl.trans (hmono.trans (add_le_add_left (hhi n) _))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hc.le hb.le) ((div_lt_one hb).mpr hcb)).const_mul (M + volume.real S * L)
  rw [mul_zero] at ht
  apply (mul_pos hVpos hδ).not_ge
  apply ge_of_tendsto ht
  filter_upwards with n
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hb n)]
  exact hlower n

end BinomialPowerSums.SignedFreedom
