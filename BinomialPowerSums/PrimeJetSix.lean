import BinomialPowerSums.PrimeJetAnalyticField
import BinomialPowerSums.PrimeJetDixonJets
import BinomialPowerSums.PrimeJetFranelBasis

/-! # Simultaneous independence of the six ordinary and alternating cubic jets

First treat the two ordinary seed jets. The inner singularity of the
Dixon series then separates its two jets from every ordinary seed
derivative through exponent four. Finally the two prime denominator
exponents separate both secondary Franel jets from all seed jets.
-/

namespace BinomialPowerSums.PrimeJet

open Filter Topology CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] analyticAlgebra

theorem stable_outer : StableBase (field outerRows) laurentD := by
  intro a
  have hm : laurentD a.val ∈ field outerRows := by
    refine deriv_adjoin_mem laurentD stable_ratfunc (le_refl (field outerRows)) ?_ a.property
    rintro _ ⟨r,hr,hr',d,rfl⟩
    rw [laurentD_jet]
    exact IntermediateField.subset_adjoin _ _ ⟨r,hr,hr',d+1,rfl⟩
  exact ⟨⟨_,hm⟩,rfl⟩

namespace Dixon

theorem quotient_over_outer :
    Transcendental (field outerRows) ((cubic : LaurentSeries ℂ) / (regularized : LaurentSeries ℂ)) := by
  apply over_outer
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

theorem jets_over_outer :
    AlgebraicIndependent (field outerRows)
      (fun i : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) i.val) :=
  cubic_initial_jets_over _ stable_outer quotient_over_outer

end Dixon

private abbrev f3 (n : ℕ) := (ordinary 3 n : ℚ)
private abbrev t3 (n : ℕ) := (alternating 3 n : ℚ)

/-- Independence of the cubic seed jets in both families together. -/
theorem cubic_seed_jets :
    AlgebraicIndependent (RatFunc ℂ) (Sum.elim
      (fun i : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) i.val)
      (fun i : Fin 2 ↦ jet (fun n ↦ (ordinary 3 n : ℚ)) i.val)) := by
  apply cubic_initial_jets.sumElim_of_tower (S := field outerRows) _ Dixon.jets_over_outer
  rintro _ ⟨i,rfl⟩
  have hm : jet f3 i.val ∈ field outerRows :=
    IntermediateField.subset_adjoin _ _ ⟨3,by decide,by decide,i.val,rfl⟩
  exact ⟨⟨_,hm⟩,rfl⟩

theorem dixon_in_seeds (d : ℕ) : jet (fun n ↦ (alternating 3 n : ℚ)) d ∈ field seeds := by
  apply IntermediateField.subset_adjoin
  refine ⟨.alternating 0,(Label.alternating 0).seedIndex,rfl,d,?_⟩
  change jet (alternatingCompanion 3 0) d = _
  rw [show alternatingCompanion 3 0 = t3 by ext n; simp [t3]]

/-- The four ordinary and two alternating cubic jets are simultaneously
algebraically independent over the complex rational function field. -/
theorem cubic_six : AlgebraicIndependent (RatFunc ℂ)
    (Sum.elim (fun k : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) k.val)
      (fun z : Σ _j : Fin (Label.ordinary 0).width, Fin 2 ↦
        jet ((Label.ordinary 0).companion z.1) z.2.val)) := by
  have h := cubic_seed_jets.sumElim_of_tower (S := field seeds) (by
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact ⟨⟨_,dixon_in_seeds i.val⟩,rfl⟩
    | inr i => exact ⟨⟨_,primary_in_seeds i.val⟩,rfl⟩) cubic_companion_jets
  let e : Fin 2 ⊕ (Σ _j : Fin (Label.ordinary 0).width, Fin 2) → Fin 2 ⊕ Fin 2 ⊕ Fin 2 :=
    Sum.elim (fun k ↦ Sum.inr (Sum.inl k))
      (fun z ↦ if z.1.val = 0 then Sum.inr (Sum.inr z.2) else Sum.inl z.2)
  have hinj : Function.Injective e := by
    rintro (i | ⟨j,i⟩) (l | ⟨k,l⟩)
    · simp [e]
    · change Fin 2 at k
      fin_cases k <;> simp [e]
    · change Fin 2 at j
      fin_cases j <;> simp [e]
    · change Fin 2 at j k
      fin_cases j <;> fin_cases k <;> simp [e] <;> rintro rfl <;> rfl
  convert! h.comp e hinj using 1
  funext z
  rcases z with i | ⟨j,i⟩
  · rfl
  · change Fin 2 at j
    fin_cases j
    · change jet (ordinaryCompanion 3 0) i.val = jet f3 i.val
      rw [show ordinaryCompanion 3 0 = f3 by ext n; simp [f3]]
    · rfl

end
end BinomialPowerSums.PrimeJet
