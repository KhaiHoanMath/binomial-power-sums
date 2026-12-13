import BinomialPowerSums.NegativeKernel
import BinomialPowerSums.CertificateSupport
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Removal of the crossed poles in the vertical integral

At an integer `k`, split the sine into `(z-k)` times its divided
difference based at `k`. The second factor is holomorphic and nonzero
at `k`. A zero of order `l` in the numerator therefore gives a local
holomorphic formula. Defining the value at each pole by its punctured
limit makes all these local formulas agree.
-/

namespace BinomialPowerSums.NegativeKernel
open Polynomial Filter Finset
open scoped Real Topology
noncomputable section

private def sine (z : ℂ) := Complex.sin (π * z)
private def cosine (z : ℂ) := Complex.cos (π * z)

private theorem dsine (z : ℂ) : HasDerivAt sine (cosine z * π) z := by
  simpa only [sine, cosine, mul_one, Function.comp_def, id_eq] using!
    (Complex.hasDerivAt_sin (π*z)).comp z ((hasDerivAt_id z).const_mul (π:ℂ))

private theorem dcosine (z : ℂ) : DifferentiableAt ℂ cosine z := by
  exact (Complex.differentiable_cos _).comp z
    ((hasDerivAt_id z).const_mul (π:ℂ)).differentiableAt

private theorem sine_root {z : ℂ} (h : sine z = 0) : ∃ k : ℤ, z = k := by
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
  refine ⟨k, mul_left_cancel₀ (show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) ?_⟩
  rw [hk, mul_comm]

private theorem slope_ne {z : ℂ} (h : sine z = 0) : dslope sine z z ≠ 0 := by
  rw [dslope_same, (dsine z).deriv]
  have hc : cosine z ≠ 0 := by
    rcases Complex.sin_eq_zero_iff_cos_eq.mp h with hs | hs <;> unfold cosine <;>
      rw [hs] <;> norm_num
  exact mul_ne_zero hc (by exact_mod_cast Real.pi_ne_zero)

private theorem sine_factor {z : ℂ} (h : sine z = 0) (w : ℂ) :
    (w-z) * dslope sine z w = sine w := by
  simpa only [smul_eq_mul, h, sub_zero] using sub_smul_dslope sine z w

private theorem cancel_at {P Q : ℚ[X]} {k : ℤ} {c l : ℕ}
    (hP : P = (X - C (k:ℚ))^l * Q) (hk : sine k = 0)
    {w : ℂ} (hw : w ≠ k) :
    integrand P c l w = aeval w Q * (cosine w ^ c / dslope sine (k:ℂ) w ^ l) := by
  change aeval w P * (cosine w ^ c / sine w ^ l) = _
  rw [hP, map_mul, map_pow, map_sub, aeval_X, aeval_C, ← sine_factor hk w, mul_pow]
  have hcast : algebraMap ℚ ℂ (k:ℚ) = k := by simp
  rw [hcast, ← mul_div_assoc, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero l (sub_ne_zero.mpr hw)),
    mul_div_assoc]

/-- There is a single holomorphic extension across all integer poles
in the closed strip. The vertical integrals only use its values away
from the real axis. -/
theorem remove (P : ℚ[X]) (c l : ℕ) (a b : ℝ)
    (hp : ∀ k : ℤ, (k:ℝ) ∈ Set.Icc a b → (X - C (k:ℚ)) ^ l ∣ P) :
    ∃ f : ℂ → ℂ, (∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ f z) ∧
      (∀ z : ℂ, z.im ≠ 0 → f z = integrand P c l z) := by
  classical
  let F (z : ℂ) := if sine z = 0 then limUnder (𝓝[≠] z) (integrand P c l)
    else integrand P c l z
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    by_cases h : sine z = 0
    · obtain ⟨k,rfl⟩ := sine_root h
      obtain ⟨Q,hQ⟩ := hp k (by simpa using hz)
      let G (w : ℂ) := aeval w Q * (cosine w ^ c / dslope sine (k:ℂ) w ^ l)
      have hd : DifferentiableAt ℂ (dslope sine (k:ℂ)) (k:ℂ) :=
        ((Complex.differentiableOn_dslope (s:=Set.univ) univ_mem).mpr
          (show Differentiable ℂ sine from fun x => (dsine x).differentiableAt).differentiableOn
        ).differentiableAt univ_mem
      have hn := slope_ne h
      have hg : DifferentiableAt ℂ G (k:ℂ) :=
        Q.differentiableAt_aeval.mul (((dcosine _).pow _).div (hd.pow _) (pow_ne_zero _ hn))
      have ht : Tendsto (integrand P c l) (𝓝[≠] (k:ℂ)) (𝓝 (G k)) := by
        apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (cancel_at hQ h hw).symm
      apply hg.congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually_ne hn] with w hw
      by_cases hwk : w = (k:ℂ)
      · subst w
        exact (if_pos h).trans ht.limUnder_eq
      · have hs : sine w ≠ 0 := by
          rw [← sine_factor h w]
          exact mul_ne_zero (sub_ne_zero.mpr hwk) hw
        exact (if_neg hs).trans (cancel_at hQ h hwk)
    · have hg : DifferentiableAt ℂ (integrand P c l) z :=
        P.differentiableAt_aeval.mul (((dcosine _).pow _).div
          ((dsine z).differentiableAt.pow _) (pow_ne_zero _ h))
      apply hg.congr_of_eventuallyEq
      filter_upwards [(dsine z).continuousAt.eventually_ne h] with w hw
      exact if_neg hw
  · intro z hz
    apply if_neg
    intro h
    obtain ⟨k,rfl⟩ := sine_root h
    exact hz (by simp)

/-- Every integer between the initial line and the center of this
rising product is a zero of multiplicity at least `l`. -/
theorem rising_dvd (r h l : ℕ) (hl : l ≤ r) (k : ℤ)
    (hk : (k:ℝ) ∈ Set.Icc (-((h:ℝ)+1)/2) (-1/2)) :
    (X - C (k:ℚ)) ^ l ∣ RationalCertificate.risingRows r h := by
  have h₁ : -(h:ℤ)-1 ≤ 2*k := by
    exact_mod_cast (show -(h:ℝ)-1 ≤ 2*k by linarith [hk.1])
  have h₂ : 2*k ≤ -1 := by
    exact_mod_cast (show 2*(k:ℝ) ≤ -1 by linarith [hk.2])
  let i := (-k-1).toNat
  have hi : i < h := by dsimp [i]; omega
  have he : (k:ℚ) = -((i+1:ℕ):ℚ) := by
    exact_mod_cast (show k = -((i+1:ℕ):ℤ) by dsimp [i]; omega)
  rw [he, map_neg, map_natCast, sub_neg_eq_add]
  exact (pow_dvd_pow _ hl).trans
    (dvd_prod_of_mem (fun t : ℕ => (X + ((t+1:ℕ):ℚ[X]))^r) (mem_range.mpr hi))

end
end BinomialPowerSums.NegativeKernel
