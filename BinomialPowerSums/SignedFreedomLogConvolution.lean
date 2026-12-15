import BinomialPowerSums.SignedFreedomLogSlices
import BinomialPowerSums.FourierSliceTransform

/-!
# Convolution with a marked angular factor

We distinguish one factor among the compactly supported angular
windows. The full integral factors into one-variable integrals, with
the Jacobian coming from the angular sum in turns.
-/

namespace BinomialPowerSums.SignedFreedom.LogKernel

open FourierSlices FourierBeta FourierSliceTransform Real Complex Finset Set MeasureTheory
open scoped FourierTransform
noncomputable section

private theorem scaled_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) :
    (∫ s : ℝ, f (a*s-b)) = |a⁻¹| • ∫ s, f s := by
  exact (Measure.integral_comp_mul_left (fun z ↦ f (z-b)) a).trans
    (by rw [integral_sub_right_eq_self])

variable {d : ℕ}

def conv (f : Fin (d+1) → ℝ → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∏ i, f i (angles (2*π*z.1) z.2 i)

theorem convolution (f : Fin (d+1) → ℝ → ℂ)
    (hc : ∀ i, Continuous (f i)) (hf : ∀ i, Integrable (f i)) :
    Integrable (conv f) ∧
    (∫ z, conv f z) = (((2*π:ℝ)⁻¹):ℂ) * ∏ i, ∫ x, f i x := by
  let F := fun (s : ℝ) (x : Fin d → ℝ) ↦ f 0 (2*π*s-∑ i, x i) * ∏ i, f i.succ (x i)
  have he : conv f = Function.uncurry F := by
    funext z
    simp [conv,angles,Fin.prod_univ_succ,F,Function.uncurry]
  have hFC : Continuous (Function.uncurry F) := by
    dsimp [Function.uncurry,F]; fun_prop
  have ha : 0 < 2*π := by positivity
  have hI : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff' hFC.aestronglyMeasurable).mpr
    constructor
    · apply Filter.Eventually.of_forall
      intro x
      change Integrable (fun s : ℝ ↦ f 0 (2*π*s-∑ i, x i) * ∏ i, f i.succ (x i))
      have hx := (hf 0).comp_sub_right (∑ i : Fin d, x i)
      exact (hx.comp_mul_left' ha.ne').mul_const _
    · change Integrable (fun x : Fin d → ℝ ↦ ∫ s : ℝ,
        ‖f 0 (2*π*s-∑ i, x i) * ∏ i, f i.succ (x i)‖)
      simp_rw [norm_mul, integral_mul_const, scaled_shift (fun u ↦ ‖f 0 u‖)]
      exact (Integrable.fintype_prod (fun i : Fin d ↦ hf i.succ)).norm.const_mul _
  rw [he]
  refine ⟨hI,?_⟩
  refine (integral_prod _ hI).trans ?_
  change (∫ s, ∫ x, F s x) = _
  rw [integral_integral_swap hI]
  simp only [F, integral_mul_const, scaled_shift, abs_of_pos (inv_pos.mpr ha),
    Complex.real_smul, integral_const_mul, Fin.prod_univ_succ]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d ↦ ℝ) (fun i ↦ f i.succ)]
  push_cast
  ring

def logWave (n : ℕ) (w x : ℝ) : ℂ := angularWave n w x * Real.log (cosineWindow x)

private theorem log_cont (n : ℕ) (hn : 0 < n) (w : ℝ) : Continuous (logWave n w) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*n ≠ 0 by omega)
  have he : logWave n w = fun x ↦ (cosineWindow x:ℂ)^k * phase w (x/(2*π)) *
      ((cosineWindow x * Real.log (cosineWindow x):ℝ):ℂ) := by
    funext x
    rw [logWave,angularWave,hk,pow_succ,Complex.ofReal_mul]
    ring
  rw [he]
  have h : Continuous (fun x ↦ cosineWindow x * Real.log (cosineWindow x)) :=
    Real.continuous_mul_log.comp continuous_cosineWindow
  unfold phase
  fun_prop

theorem log_off (n : ℕ) (w x : ℝ) (hx : x ∉ Icc (-π) π) : logWave n w x = 0 := by
  simp [logWave,cosineWindow_off hx]

def pick (n : ℕ) (w : ℝ) (i j : Fin (d+1)) : ℝ → ℂ :=
  if j=i then logWave n w else angularWave n w

theorem marked_convolution (n : ℕ) (hn : 0 < n) (w : ℝ) (i : Fin (d+1)) :
    Integrable (conv (pick n w i)) ∧
    (∫ z, conv (pick n w i) z) =
      (((2*π:ℝ)⁻¹):ℂ) * ((∫ x, logWave n w x) * (∫ x, angularWave n w x)^d) := by
  have hc (j) : Continuous (pick n w i j) := by
    unfold pick
    split
    · exact log_cont n hn w
    · unfold angularWave phase; fun_prop
  have hf (j) : Integrable (pick n w i j) := by
    apply (hc j).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro' isCompact_Icc isClosed_Icc
    intro x hx
    unfold pick
    split
    · exact log_off n w x hx
    · simp [angularWave,cosineWindow_off hx,hn.ne']
  obtain ⟨hi,he⟩ := convolution _ hc hf
  refine ⟨hi,he.trans ?_⟩
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have hh : (∏ j ∈ univ.erase i, ∫ x, pick n w i j x) = (∫ x, angularWave n w x)^d := by
    rw [prod_congr rfl (g:=fun _ ↦ ∫ x, angularWave n w x) (fun j hj ↦ by
      simp [pick,(mem_erase.mp hj).1]),prod_const,card_erase_of_mem (mem_univ i)]
    simp
  rw [hh]
  simp [pick]

end
end BinomialPowerSums.SignedFreedom.LogKernel
