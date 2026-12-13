import BinomialPowerSums.CoincidentHarmonicRank
import BinomialPowerSums.CoincidentFamilyRecovery

/-! # All sufficiently large exponents escape every finite harmonic span

The earlier infinite-rank argument selected an independent sequence.
Here the same actual coefficient asymptotics prove the stronger eventual
statement: every finite-dimensional subspace of rational power series
contains only finitely many affine harmonic corrections. Thus any finite
independent collection can be extended by every sufficiently large exponent.
-/
namespace BinomialPowerSums.Coincident.Prescribed
open Finset Filter PowerSeries Submodule HarmonicRank HarmonicDigits
open scoped Topology PowerSeries
noncomputable section

/-- A finite nonzero combination with distinct positive exponential scales
is nonzero at every sufficiently large parameter. -/
theorem combination_eventually_ne_zero
    (f : ℕ → ℕ → ℝ) (b c : ℕ → ℝ)
    (hb : StrictMono b) (hbpos : ∀ n, 0 < b n) (hc : ∀ n, c n ≠ 0)
    (hl : ∀ n, Tendsto (fun r : ℕ ↦ f n r/(b n)^r) atTop (𝓝 (c n)))
    (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∃ i ∈ s, a i ≠ 0) :
    ∀ᶠ r in atTop, ∑ j ∈ s, a j*f j r ≠ 0 := by
  classical
  let t := s.filter fun j ↦ a j ≠ 0
  obtain ⟨i,hi,hai⟩ := ha
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hai⟩⟩
  let m := t.max' ht
  have hm : m ∈ t := t.max'_mem ht
  have ham : a m ≠ 0 := (mem_filter.mp hm).2
  have hterm (j : ℕ) (hj : j ∈ t) :
      Tendsto (fun r : ℕ ↦ (a j*f j r)/(b m)^r) atTop
        (𝓝 (if j=m then a m*c m else 0)) := by
    by_cases he : j=m
    · subst j
      simpa only [mul_div_assoc,ite_true] using (hl m).const_mul (a m)
    · have hjm : j < m := lt_of_le_of_ne (t.le_max' j hj) he
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (hbpos j).le (hbpos m).le)
        ((div_lt_one (hbpos m)).mpr (hb hjm))
      have h := ((hl j).mul hp).const_mul (a j)
      simp only [mul_zero] at h
      rw [if_neg he]
      convert h using 1
      ext r
      rw [div_pow]
      field_simp [(hbpos j).ne',(hbpos m).ne']
  have hh := tendsto_finsetSum t hterm
  have hlim : (∑ j ∈ t, if j=m then a m*c m else (0:ℝ)) = a m*c m := by
    simp only [sum_ite_eq',if_pos hm]
  rw [hlim] at hh
  filter_upwards [hh.eventually_ne (mul_ne_zero ham (hc m))] with r hr
  intro hz
  apply hr
  rw [← sum_div]
  have hs : ∑ j ∈ t, a j*f j r = ∑ j ∈ s, a j*f j r := by
    apply sum_subset (filter_subset _ _)
    intro j hj hjt
    have hjz : a j = 0 := by simpa [t,mem_filter,hj] using hjt
    simp [hjz]
  rw [hs,hz,zero_div]

/-- Every nontrivial finite rational combination of coefficient rows is
nonzero at every sufficiently large exponent, not merely at some exponent. -/
theorem affine_combination_eventually_ne_zero
    (s : Finset ℕ) (a : ℕ → ℚ) (ha : ∃ i ∈ s, a i ≠ 0) :
    ∀ᶠ r in atTop, ∑ j ∈ s, a j*coeff (j+2) (affine (r+5)) ≠ 0 := by
  have h := combination_eventually_ne_zero realRows
    (fun n ↦ (peak (n+2):ℝ)) (fun n ↦ leading (n+2)*(peak (n+2):ℝ)^5)
    (by
      intro a b hab
      change (peak (a+2):ℝ) < (peak (b+2):ℝ)
      exact_mod_cast peak_strictMonoOn (by change 1 ≤ a+2; omega)
        (by change 1 ≤ b+2; omega) (Nat.add_lt_add_right hab 2))
    (fun n ↦ by exact_mod_cast peak_pos (n+2))
    (fun n ↦ (shifted_leading_pos n).ne') shifted_affine_limit
    s (fun n ↦ (a n:ℝ)) (by
      obtain ⟨i,hi,hai⟩ := ha
      exact ⟨i,hi,by exact_mod_cast hai⟩)
  filter_upwards [h] with r hr
  intro hz
  apply hr
  simp only [realRows,rationalRows,← mul_div_assoc,← sum_div]
  have hzR : ∑ j ∈ s, (a j:ℝ)*(coeff (j+2) (affine (r+5)):ℚ) = 0 := by
    exact_mod_cast hz
  rw [hzR,zero_div]

/-- Any finite-dimensional rational subspace contains only finitely many
members of the actual affine harmonic family. -/
theorem eventually_affine_not_mem (V : Submodule ℚ ℚ⟦X⟧) [Module.Finite ℚ V] :
    ∀ᶠ r in atTop, affine r ∉ V := by
  classical
  let n := Module.finrank ℚ (V →ₗ[ℚ] ℚ)+1
  let row : Fin n → V →ₗ[ℚ] ℚ := fun i ↦ (coeff (i.val+2)).comp V.subtype
  have hdep : ¬ LinearIndependent ℚ row := by
    intro h
    have hd := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hd
    dsimp only [n] at hd
    omega
  obtain ⟨a,ha,i,hai⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let aa : ℕ → ℚ := fun j ↦ if hj : j<n then a ⟨j,hj⟩ else 0
  have haa : ∃ i ∈ range n, aa i ≠ 0 := by
    refine ⟨i.val,mem_range.mpr i.isLt,?_⟩
    simpa only [aa,dif_pos i.isLt] using hai
  have hev := affine_combination_eventually_ne_zero (range n) aa haa
  have hshift : ∀ᶠ r in atTop, affine (r+5) ∉ V := by
    filter_upwards [hev] with r hr
    intro hmem
    apply hr
    let x : V := ⟨affine (r+5),hmem⟩
    have hh := LinearMap.congr_fun ha x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,
      row,LinearMap.comp_apply,Submodule.subtype_apply,smul_eq_mul,x] at hh
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [aa] using hh
  rcases eventually_atTop.mp hshift with ⟨N,hN⟩
  filter_upwards [eventually_ge_atTop (N+5)] with r hr
  have hr5 : 5 ≤ r := by omega
  have h := hN (r-5) (by omega)
  simpa only [Nat.sub_add_cancel hr5] using h

/-- Every finite independent prescribed harmonic family admits every
sufficiently large exponent as its next independent member. -/
theorem eventually_affine_extension {ι : Type*} [Finite ι]
    (e : ι → ℕ) (he : LinearIndependent ℚ (fun i ↦ affineHarmonic (e i))) :
    ∀ᶠ r in atTop, LinearIndependent ℚ
      (fun o : Option ι ↦ o.elim (affineHarmonic r) (fun i ↦ affineHarmonic (e i))) := by
  let V := Submodule.span ℚ (Set.range fun i ↦ affineHarmonic (e i))
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  filter_upwards [eventually_affine_not_mem V] with r hr
  simpa only [Option.casesOn'_eq_elim,affine,affineHarmonic] using he.option hr

end
end BinomialPowerSums.Coincident.Prescribed
