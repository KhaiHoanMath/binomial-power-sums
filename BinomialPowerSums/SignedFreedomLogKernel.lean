import BinomialPowerSums.FourierSliceTransform
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# A logarithmic Fourier coefficient

A logarithmic insertion into the cosine integral records the average
of the two harmonic increments. We compute its coefficients by
integration by parts on the open interval between consecutive zeros.
-/

namespace BinomialPowerSums.SignedFreedom.LogKernel

open FourierBeta Complex Real MeasureTheory intervalIntegral Set
noncomputable section

def L (x : ℝ) : ℝ := Real.log 2 + Real.log (Real.cos (π*x))

def B (n k : ℕ) (x : ℝ) : ℂ := (1+phase 1 x)^n * phase (-k) x

def A (n k : ℕ) (x : ℝ) : ℂ := B n k x * L x

def marked (n k : ℕ) : ℂ := ∫ x in (-(1/2):ℝ)..(1/2), A n k x

private theorem B_cont (n k : ℕ) : Continuous (B n k) := by unfold B phase; fun_prop

theorem phase_cos (x : ℝ) :
    1 + phase 1 x = 2*(Real.cos (π*x):ℂ) * Complex.exp ((↑(π*x):ℂ)*I) := by
  rw [Complex.ofReal_cos, Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
  unfold phase
  rw [show -(↑(π*x):ℂ)*I + ↑(π*x)*I = 0 by ring, Complex.exp_zero, add_comm]
  congr 2
  push_cast; ring

theorem A_cont (n k : ℕ) : Continuous (A (n+1) k) := by
  have he : A (n+1) k = fun x ↦ B n k x * 2 * Complex.exp ((↑(π*x):ℂ)*I) *
      ((Real.cos (π*x) * Real.log 2 + Real.cos (π*x) * Real.log (Real.cos (π*x)) : ℝ) : ℂ) := by
    funext x
    rw [A,B,pow_succ,phase_cos,B,phase_cos,L]
    push_cast; ring
  rw [he]
  have h : Continuous (fun x : ℝ ↦ Real.cos (π*x) * Real.log (Real.cos (π*x))) :=
    Real.continuous_mul_log.comp (by fun_prop : Continuous (fun x : ℝ ↦ Real.cos (π*x)))
  have := B_cont n k
  fun_prop

theorem reflect (n : ℕ) : marked n 0 = marked n n := by
  unfold marked
  have hr := intervalIntegral.integral_comp_neg (A n n) (a:=-(1/2)) (b:=1/2)
  rw [neg_neg] at hr
  rw [← hr]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [A,L,mul_neg,Real.cos_neg,B,Nat.cast_zero,neg_zero]
  congr 1
  have h : 1+phase 1 x = (1+phase 1 (-x)) * phase 1 x := by
    rw [add_mul, one_mul, show phase 1 (-x) * phase 1 x = 1 by
      unfold phase; rw [← Complex.exp_add]; simp]
    ring
  rw [h, mul_pow,mul_assoc,show phase 0 x = 1 by simp [phase], mul_one]
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

private theorem phase_deriv (a x : ℝ) :
    HasDerivAt (phase a) ((2*π*a*I)*phase a x) x := by
  unfold phase
  have h := ((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul ((↑(2*π*a):ℂ)*I)).cexp
  convert h using 1 <;> simp [Complex.ofRealCLM_apply,mul_comm]

private theorem L_phase (x : ℝ) (hx : x ∈ Ioo (-(1/2):ℝ) (1/2)) :
    ∃ l : ℂ, HasDerivAt (fun y ↦ (L y:ℂ)) l x ∧
      (1+phase 1 x) * l = 2*π*I*(phase 1 x - (1+phase 1 x)/2) := by
  have hc : Real.cos (π*x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1,pi_pos],by nlinarith [hx.2,pi_pos]⟩).ne'
  have h := (((((hasDerivAt_id' x).const_mul π).cos).log hc).const_add
    (Real.log 2)).ofReal_comp
  refine ⟨_,h,?_⟩
  have hs : 1 - phase 1 x = -2 * Real.sin (π*x) * I * Complex.exp ((↑(π*x):ℂ)*I) := by
    rw [Complex.ofReal_sin,Complex.sin]
    unfold phase
    have he : (2*π*1:ℝ)*I*(x:ℂ) = (↑(π*x):ℂ)*I + (↑(π*x):ℂ)*I := by push_cast; ring
    rw [he,Complex.exp_add]
    have hmul : Complex.exp (-(↑(π*x):ℂ)*I) * Complex.exp ((↑(π*x):ℂ)*I) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [neg_mul] at hmul
    field_simp
    ring_nf
    rw [Complex.I_sq]
    linear_combination -hmul
  rw [show phase 1 x - (1+phase 1 x)/2 = -(1-phase 1 x)/2 by ring, hs, phase_cos]
  push_cast
  have hc' : Complex.cos (π*x) ≠ 0 := by
    simpa using (show (Real.cos (π*x):ℂ) ≠ 0 by exact_mod_cast hc)
  field_simp
  simp

theorem dA (n k : ℕ) (x : ℝ) (hx : x ∈ Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt (A (n+1) (k+1))
      (2*π*I * ((n+1)*A n k x - (k+1)*A (n+1) (k+1) x +
        (B n k x - B (n+1) (k+1) x/2))) x := by
  obtain ⟨l,hl,hphase⟩ := L_phase x hx
  have hfreq : phase (-(k:ℝ)) x = phase 1 x * phase (-↑(k+1:ℕ)) x := by
    unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h := ((((phase_deriv 1 x).const_add 1).pow (n+1)).mul
    (phase_deriv (-↑(k+1:ℕ)) x)).mul hl
  refine h.congr_deriv ?_
  simp only [A,B,hfreq,Nat.add_sub_cancel,pow_succ,Pi.mul_apply,Pi.pow_apply]
  push_cast at *
  linear_combination (1+phase 1 x)^n * phase (-(k+1)) x * hphase

end
end BinomialPowerSums.SignedFreedom.LogKernel
