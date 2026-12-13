import BinomialPowerSums.CoincidentAffineEvaluation

/-! # Prescribed exponents from positive-boundary nonextension

The greatest exponent in any nonzero finite formal relation would express
its harmonic numerator as an analytic multiple of its seed across the
positive convergence boundary. All other exponents are strictly smaller
and hence regular there. The only input is the stated actual boundary
nonextension theorem; no generic independence hypothesis is introduced.
-/
namespace BinomialPowerSums.Coincident.HarmonicRank
open Filter Topology Finset PowerSeries HarmonicDigits
open scoped PowerSeries
noncomputable section

def BoundaryNonextension (r : ℕ) : Prop :=
  ¬ ∃ q : ℝ → ℝ, AnalyticAt ℝ q 1 ∧
    rawValue r r =ᶠ[𝓝[<] 1] (fun x ↦ q x*seedValue r r x)

/-- The full prescribed ordinary harmonic family follows from actual
nonextension of each member at its positive boundary. -/
theorem prescribed_affine_independent_of_boundary
    (hboundary : ∀ r, 5 ≤ r → BoundaryNonextension r) :
    LinearIndependent ℚ (fun r : {r : ℕ // 5 ≤ r} ↦ affineHarmonic r.val) := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  by_contra hai
  let t := s.filter fun j ↦ a j ≠ 0
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hai⟩⟩
  let m := t.max' ht
  have hm : m ∈ t := t.max'_mem ht
  have hcm : a m ≠ 0 := (mem_filter.mp hm).2
  have hrel : ∑ j ∈ t,a j • affineHarmonic j.val=0 := by
    rw [← ha]
    apply sum_subset (filter_subset _ _)
    intro j hj hjt
    have hzero : a j=0 := by simpa [t,mem_filter,hj] using hjt
    simp [hzero]
  have hle (j : {r : ℕ // 5 ≤ r}) (hj : j ∈ t) : j.val ≤ m.val := t.le_max' j hj
  have hlt (j : {r : ℕ // 5 ≤ r}) (hj : j ∈ t.erase m) : j.val < m.val :=
    lt_of_le_of_ne (hle j (mem_of_mem_erase hj)) (by
      intro he
      exact (mem_erase.mp hj).1 (Subtype.ext he))
  let S : ℝ → ℝ := fun x ↦ ∑ j ∈ t.erase m,(a j:ℝ)*affineValue j.val m.val x
  let q : ℝ → ℝ := fun x ↦
    ((a m:ℝ)*(((m.val:ℝ)-3)*harmonicValue 4 m.val x-
      ((m.val:ℝ)-4)*harmonicValue 3 m.val x)-S x)/((a m:ℝ)*m.val)
  apply hboundary m.val m.property
  refine ⟨q,?_,?_⟩
  · have hS : AnalyticAt ℝ S 1 := by
      apply Finset.analyticAt_fun_sum
      intro j hj
      exact analyticAt_const.mul (smaller_affine_analytic j.val m.val j.property (hlt j hj))
    have h3 := smaller_harmonic_analytic 3 m.val (by decide) (by have := m.property; omega)
    have h4 := smaller_harmonic_analytic 4 m.val (by decide) (by have := m.property; omega)
    exact ((analyticAt_const.mul ((analyticAt_const.mul h4).sub
      (analyticAt_const.mul h3))).sub hS).div_const
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with x hx1 hx0
    have he := affine_relation_evaluates t Subtype.val a m.val
      (fun j _ ↦ j.property) hle hrel hx0.le hx1
    have hs : (∑ j ∈ t.erase m,(a j:ℝ)*affineValue j.val m.val x)+
        (a m:ℝ)*affineValue m.val m.val x=0 := by
      rw [sum_erase_add _ _ hm]
      exact he
    have hseed : seedValue m.val m.val x ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num)
        (seedValue_ge_one m.val m.val (by have := m.property; omega) hx0.le
          (scaled_interior (le_refl _) hx0.le hx1)))
    have hcoeff : (a m:ℝ) ≠ 0 := by exact_mod_cast hcm
    have hmR : (m.val:ℝ) ≠ 0 := by exact_mod_cast (show m.val ≠ 0 by have := m.property; omega)
    change S x+(a m:ℝ)*((m.val:ℝ)*rawValue m.val m.val x/seedValue m.val m.val x-
      ((m.val:ℝ)-3)*harmonicValue 4 m.val x+
      ((m.val:ℝ)-4)*harmonicValue 3 m.val x)=0 at hs
    change rawValue m.val m.val x=q x*seedValue m.val m.val x
    dsimp only [q]
    field_simp [hseed,hcoeff,hmR] at hs ⊢
    nlinarith [hs]

end
end BinomialPowerSums.Coincident.HarmonicRank
