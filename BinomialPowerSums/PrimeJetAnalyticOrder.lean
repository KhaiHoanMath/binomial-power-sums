import BinomialPowerSums.PrimeJetAnalyticRing

/-! # Slow unbounded growth over analytic coefficients

For a putative relation, take the least order of vanishing of any
nonzero coefficient. Among the coefficients with this order choose
the one of highest index. After division by its power of the distance
and of the unbounded function only its leading term survives.
-/

namespace BinomialPowerSums.PrimeJet

open Filter Topology Finset
noncomputable section

theorem no_analytic_relation (s : Finset ℕ) (p : ℕ → analyticRing)
    (hS : s.Nonempty) (hp : ∀ i ∈ s, p i ≠ 0)
    (z w : ℝ → ℂ) (c : ℂ) (hc : c ∈ Metric.ball (0:ℂ) diskRadius)
    (hz : Tendsto z atTop (𝓝 c)) (hne : ∀ᶠ t in atTop, z t ≠ c ∧ w t ≠ 0)
    (hw : Tendsto (fun t ↦ (w t)⁻¹) atTop (𝓝 0))
    (hs : ∀ i : ℕ, Tendsto (fun t ↦ (z t - c)*w t^i) atTop (𝓝 0))
    (hrel : ∀ᶠ t in atTop, ∑ i ∈ s, localValue (p i) (z t) * w t^i = 0) : False := by
  classical
  have hfact (i : ℕ) : ∃ m : ℕ, ∃ g : ℂ → ℂ, i ∈ s →
      AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
      ∀ᶠ x in 𝓝 c, localValue (p i) x = (x-c)^m * g x := by
    by_cases hi : i ∈ s
    · obtain ⟨m,g,hg,hg0,h⟩ := (analytic_localValue (p i) c hc).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
        (local_nonzero _ (hp i hi) hc)
      exact ⟨m,g,fun _ ↦ ⟨hg,hg0,h⟩⟩
    · exact ⟨0,0,fun h ↦ (hi h).elim⟩
  choose m g hg using hfact
  obtain ⟨b,hb,hmin⟩ := s.exists_min_image m hS
  let r := s.filter (fun i ↦ m i = m b)
  have hr : r.Nonempty := ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  let d := r.max' hr
  have hd : d ∈ r := max'_mem r hr
  obtain ⟨hd',hmd⟩ := mem_filter.mp hd
  let H (i : ℕ) (t : ℝ) := (z t - c)^(m i - m b) * g i (z t) * w t^i / w t^d
  have he : (fun t ↦ ∑ i ∈ s, H i t) =ᶠ[atTop] (fun _ ↦ (0:ℂ)) := by
    have hall : ∀ᶠ t in atTop, ∀ i ∈ s, localValue (p i) (z t) =
        (z t-c)^(m i) * g i (z t) :=
      (eventually_all_finset s).mpr fun i hi ↦ hz.eventually (hg i hi).2.2
    filter_upwards [hall,hne,hrel] with t ht hn h0
    apply mul_left_cancel₀ (pow_ne_zero (m b) (sub_ne_zero.mpr hn.1))
    rw [mul_zero, mul_sum]
    refine Eq.trans ?_ (show (∑ i ∈ s, localValue (p i) (z t) * w t^i) / w t^d = 0 by
      rw [h0,zero_div])
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    rw [ht i hi, show (z t-c)^(m i) = (z t-c)^(m b) * (z t-c)^(m i-m b) by
      rw [← pow_add,Nat.add_sub_of_le (hmin i hi)]]
    unfold H
    ring
  let lim (i : ℕ) := if i = d then g d c else 0
  have hlim (i : ℕ) (hi : i ∈ s) : Tendsto (H i) atTop (𝓝 (lim i)) := by
    have hgi := (hg i hi).1.continuousAt.tendsto.comp hz
    by_cases hm : m i = m b
    · have hle : i ≤ d := le_max' r i (mem_filter.mpr ⟨hi,hm⟩)
      rcases hle.lt_or_eq with hlt|rfl
      · have hv := hgi.mul (hw.pow (d-i))
        rw [zero_pow (by omega : d-i ≠ 0),mul_zero] at hv
        rw [show lim i = 0 by simp [lim,hlt.ne]]
        apply hv.congr'
        filter_upwards [hne] with t ht
        have hwt := ht.2
        simp only [Function.comp_apply,H,hm,tsub_self,pow_zero,one_mul,inv_pow]
        rw [show w t^d = w t^i*w t^(d-i) by rw [← pow_add,Nat.add_sub_of_le hlt.le]]
        field_simp
      · rw [show lim d = g d c by simp [lim]]
        apply hgi.congr'
        filter_upwards [hne] with t ht
        simp [H,hmd,ht.2]
    · have hlt : m b < m i := (hmin i hi).lt_of_ne (Ne.symm hm)
      have hne' : i ≠ d := by rintro rfl; exact hm hmd
      have h₁ := ((hs i).mul ((hz.sub (tendsto_const_nhds (x := c))).pow (m i-m b-1))).mul hgi
      have h₂ := h₁.mul (hw.pow d)
      rw [zero_mul,zero_mul,zero_mul] at h₂
      rw [show lim i = 0 by simp [lim,hne']]
      apply h₂.congr
      intro t
      simp only [H, Function.comp_apply, inv_pow]
      rw [show (z t-c)^(m i-m b) = (z t-c)^(m i-m b-1)*(z t-c) by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
  have hsum := tendsto_finsetSum s hlim
  have hzero := tendsto_nhds_unique hsum (tendsto_const_nhds.congr' he.symm)
  exact (hg d hd').2.1 (by simpa [lim,hd'] using hzero)

end
end BinomialPowerSums.PrimeJet
