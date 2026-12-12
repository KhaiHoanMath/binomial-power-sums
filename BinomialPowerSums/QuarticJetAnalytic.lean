import BinomialPowerSums.QuarticJetGrowth
import BinomialPowerSums.SeedLogQuarticBasis
import BinomialPowerSums.PrimeJetSix

/-! # The two Dixon jets over the full ordinary quartic field

We use the disk of radius 1/24. The logarithmic quotient at 1/27
is transcendental over the entire analytic coefficient ring.
Convergence of all derivatives of both quartic rows then transfers
the result to their differential field.
-/

namespace BinomialPowerSums.PrimeJet.Dixon

open Filter Topology CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance] analyticAlgebra

theorem quotient_over_disk :
    Transcendental analyticRing ((cubic : LaurentSeries ℂ) / (regularized : LaurentSeries ℂ)) := by
  apply analytic_quotient cubic regularized (fun t ↦ (radius t : ℂ)/27)
    (fun t ↦ (radial t : ℂ)) (fun t ↦ (v t : ℂ)) (1/27)
    (by norm_num [Metric.mem_ball,norm_div,diskRadius]) regularized_ne_zero
  · filter_upwards [radial_estimate] with t ht
    simpa [Value,cubic] using ht.1
  · filter_upwards [estimate_v] with t ht
    exact ht.2.2
  · simpa using radius_limit.ofReal.div_const 27
  · filter_upwards [estimate_v, radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
    have hne : (radius t : ℂ) ≠ 1 := by
      exact_mod_cast (show radius t ≠ 1 by unfold radius; linarith [Real.exp_pos (-t)])
    exact ⟨fun h ↦ hne ((div_left_inj' (by norm_num : (27:ℂ) ≠ 0)).mp h),
      Complex.ofReal_ne_zero.mpr (ne_of_gt hy),
      Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le ht.1))⟩
  · have hv : Tendsto (fun t ↦ v t / radial t) atTop (𝓝 0) := by
      have h27 : Tendsto (fun t ↦ (27:ℝ) / radial t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using radial_limit.inv_tendsto_atTop.const_mul 27
      apply squeeze_zero' _ _ h27
      · filter_upwards [estimate_v,radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
        exact div_nonneg (zero_le_one.trans ht.1) hy.le
      · filter_upwards [estimate_v,radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
        exact div_le_div_of_nonneg_right ht.2.1 hy.le
    simpa using hv.ofReal
  · intro i
    have hv : Tendsto (fun t ↦ Real.exp (-t) * (radial t / v t)^i) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ (radial_slow i)
      · filter_upwards [estimate_v,radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
        exact mul_nonneg (Real.exp_pos _).le (pow_nonneg
          (div_nonneg hy.le (zero_le_one.trans ht.1)) _)
      · filter_upwards [estimate_v,radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (div_nonneg hy.le (zero_le_one.trans ht.1)) (div_le_self hy.le ht.1) i) (Real.exp_pos _).le
    have hh := hv.ofReal.mul_const (-(1:ℂ)/27)
    rw [Complex.ofReal_zero, zero_mul] at hh
    apply hh.congr
    intro t
    unfold radius
    push_cast
    ring

end
end BinomialPowerSums.PrimeJet.Dixon

namespace BinomialPowerSums.QuarticJet

open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance] analyticAlgebra
attribute [local instance 2000] Ring.toIntAlgebra

theorem over_quartic {z : L} (h : Transcendental analyticRing z) :
    Transcendental (jetField labels) z := by
  let E := jetField labels
  let C := Subalgebra.algebraicClosure analyticRing (LaurentSeries ℂ)
  have he (s : ℂ⟦X⟧) (hs : s ∈ analyticRing) : emb s ∈ C :=
    isAlgebraic_algebraMap (A := LaurentSeries ℂ) (⟨s,hs⟩ : analyticRing)
  have hp (p : Polynomial ℂ) :
      algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (algebraMap _ _ p) ∈ C := by
    change ((p : RatFunc ℂ) : LaurentSeries ℂ) ∈ C
    rw [← RatFunc.coe_coe]
    exact he _ (polynomial_analytic p)
  have hc : ∀ y ∈ E, y ∈ C := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨⟨r,hr⟩,i⟩,_,d,rfl⟩ := hy
      obtain rfl : r = Label.ordinary 1 := hr
      exact he _ (derivatives_analytic i.val i.isLt d)
    | algebraMap a =>
      induction a using RatFunc.induction_on with
      | f p q _ =>
        rw [map_div₀, div_eq_mul_inv]
        exact C.mul_mem (hp p) (IsAlgebraic.inv (hp q))
    | add x y _ _ hx hy => exact C.add_mem hx hy
    | mul x y _ _ hx hy => exact C.mul_mem hx hy
    | inv x _ hx => exact IsAlgebraic.inv hx
  let e : ↥E →+* C := (algebraMap E (LaurentSeries ℂ)).codRestrict C (fun z ↦ hc _ z.property)
  exact (h.extendScalars C).of_ringHom_of_comp_eq e (RingHom.id (LaurentSeries ℂ))
    e.injective rfl

theorem field_stable : StableBase (jetField labels) laurentD := by
  intro c
  have h : laurentD c.val ∈ jetField labels := by
    refine deriv_adjoin_mem laurentD stable_ratfunc (le_refl (jetField labels)) ?_ c.property
    rintro _ ⟨i,_,k,rfl⟩
    rw [derivatives,laurentD_jet]
    exact IntermediateField.subset_adjoin _ _ ⟨i,Set.mem_univ _,k+1,rfl⟩
  exact ⟨⟨_,h⟩,rfl⟩

theorem dixon_over_quartic :
    AlgebraicIndependent (jetField labels)
      (fun i : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) i.val) :=
  Dixon.cubic_initial_jets_over _ field_stable (over_quartic Dixon.quotient_over_disk)

end
end BinomialPowerSums.QuarticJet
