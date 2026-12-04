import BinomialPowerSums.FourierTaylor
import BinomialPowerSums.FourierBeta
import BinomialPowerSums.FourierSlices
import Mathlib.Analysis.Complex.RealDeriv

/-! # The Taylor series of the finite Fourier row -/

namespace BinomialPowerSums.FourierJets

open Finset PowerSeries Filter Companions FourierBeta FourierTaylor
open scoped Topology

noncomputable section

/-- Signed sum of the finite block of shifted Fourier coefficients. -/
def finiteKernelRow (r n : ℕ) (t : ℝ) : ℂ :=
  (-1:ℂ)^n * ∑ k ∈ range (2*n+1), (-1:ℂ)^k * kernel (2*n) k t ^ r

/-- Paired Fourier modes of the hyperplane slices at odd frequencies. -/
def sliceModes (r n : ℕ) (t : ℝ) : ℂ :=
  2 * ∑ h : Fin (r/2), (FourierSlices.oddSlice r h.val n : ℂ) *
    (Real.cos ((2*h.val+1)*Real.pi*t):ℂ)

theorem jet_ofReal : jet (fun t : ℝ => (t:ℂ)) = X := by
  have h : deriv (fun t : ℝ => (t:ℂ)) = fun _ => 1 := by
    funext x
    simpa using ((hasDerivAt_id x).ofReal_comp).deriv
  ext d
  cases d with
  | zero => simp
  | succ d =>
    simp only [coeff_jet, iteratedDeriv_succ',h,iteratedDeriv_const,coeff_X]
    cases d <;> simp

@[local fun_prop] private theorem ofReal_smooth {n : WithTop ℕ∞} {x : ℝ} :
    ContDiffAt ℝ n (fun t : ℝ => (t:ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt

private def linearFactor (a : ℂ) (t : ℝ) := 1-a*(t:ℂ)

private theorem jet_linearFactor (a : ℂ) : jet (linearFactor a) = 1-C a*X := by
  have eq : linearFactor a = fun t : ℝ => (1:ℂ)+(-a)*(t:ℂ) := by funext t; simp [linearFactor,sub_eq_add_neg]
  rw [eq,jet_add (by fun_prop) (by fun_prop),jet_const_mul,jet_ofReal,jet_const]
  simp [sub_eq_add_neg]

/-- The analytic inverse factors have the manuscript's geometric Taylor series. -/
private theorem jet_invFactor (a : ℂ) :
    jet (fun t => (linearFactor a t)⁻¹) = geometric a := by
  have hn : linearFactor a 0 ≠ 0 := by simp [linearFactor]
  have hs : ContDiffAt ℝ ⊤ (linearFactor a) 0 := by unfold linearFactor; fun_prop
  have heq : (fun t => (linearFactor a t)⁻¹ * linearFactor a t) =ᶠ[𝓝 0] (fun _ => 1) :=
    (hs.continuousAt.eventually_ne hn).mono fun _ h => inv_mul_cancel₀ h
  have hh := jet_congr heq
  rw [jet_mul (hs.fun_inv hn) hs,jet_linearFactor,jet_const,map_one] at hh
  calc
    _ = jet (fun t => (linearFactor a t)⁻¹) * ((1-C a*X) * geometric a) := by
      rw [mul_comm (1-C a*X),geometric_mul_one_sub,mul_one]
    _ = geometric a := by rw [←mul_assoc,hh,one_mul]

private def invSide (a : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ∏ h ∈ range k, (linearFactor (a/((h:ℂ)+1)) t)⁻¹

private theorem smooth_invSide (a : ℂ) (k : ℕ) : ContDiffAt ℝ ⊤ (invSide a k) 0 := by
  unfold invSide
  apply contDiffAt_prod
  intro i _
  apply ContDiffAt.fun_inv
  · unfold linearFactor
    fun_prop
  · simp [linearFactor]

private theorem jet_invSide (a : ℂ) (k : ℕ) :
    jet (invSide a k) = side (fun h => a/((h:ℂ)+1)) k := by
  induction k with
  | zero =>
    have h : invSide a 0 = fun _ => 1 := by funext; simp [invSide]
    simp [h,side,jet_const]
  | succ k ih =>
    have eq : invSide a (k+1) = fun t => invSide a k t * (linearFactor (a/((k:ℂ)+1)) t)⁻¹ := by
      funext t; simp [invSide,prod_range_succ,mul_comm]
    rw [eq,jet_mul (smooth_invSide ..) (by unfold linearFactor; fun_prop (disch := simp)),
      ih,jet_invFactor]
    simp [side,prod_range_succ]

private theorem invSide_one (k : ℕ) (t : ℝ) : invSide 1 k t = (sideFactor k t)⁻¹ := by
  simp [invSide,sideFactor,linearFactor,div_eq_mul_inv, mul_comm]

private theorem invSide_neg (k : ℕ) (t : ℝ) : invSide (-1) k t = (sideFactor k (-t))⁻¹ := by
  simp [invSide,sideFactor,linearFactor,div_eq_mul_inv,mul_comm]

private theorem kernel_germ (k l : ℕ) :
    kernel (k+l) k =ᶠ[𝓝 0] fun t => ((k+l).choose k : ℂ) *
      (Real.sinc (Real.pi*t):ℂ) * invSide 1 k t * invSide (-1) l t := by
  have h1 : Continuous (sideFactor k) := by unfold sideFactor; fun_prop
  have h2 : Continuous (fun x : ℝ => sideFactor l (-x)) := by unfold sideFactor; fun_prop
  filter_upwards [h1.continuousAt.eventually_ne (by simp : sideFactor k 0 ≠ 0),
    h2.continuousAt.eventually_ne (by simp : sideFactor l (-0) ≠ 0)] with t ht ht'
  rw [invSide_one,invSide_neg,←kernel_deformed_row]
  field_simp

private theorem kernel_smooth (k l : ℕ) : ContDiffAt ℝ ⊤ (kernel (k+l) k) 0 :=
  (((contDiffAt_const.mul smooth_sinc_pi).mul (smooth_invSide 1 k)).mul (smooth_invSide (-1) l)).congr_of_eventuallyEq
    (kernel_germ k l)

private theorem analytic_invSide (a : ℂ) (k : ℕ) : AnalyticAt ℝ (invSide a k) 0 := by
  unfold invSide
  apply Finset.analyticAt_fun_prod
  intro i _
  have hx : AnalyticAt ℝ (fun t : ℝ => (t:ℂ)) 0 := Complex.ofRealCLM.analyticAt _
  exact (analyticAt_const.sub (analyticAt_const.mul hx)).inv (by simp)

theorem analytic_finiteKernelRow (r n : ℕ) : AnalyticAt ℝ (finiteKernelRow r n) 0 := by
  unfold finiteKernelRow
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro k hk
  apply analyticAt_const.mul
  apply AnalyticAt.pow
  have h : k+(2*n-k)=2*n := Nat.add_sub_of_le (mem_range_succ_iff.mp hk)
  have hh := (((analyticAt_const.mul analytic_sinc_pi).mul (analytic_invSide 1 k)).mul
    (analytic_invSide (-1) (2*n-k))).congr (kernel_germ k (2*n-k)).symm
  exact h ▸ hh

theorem analytic_sliceModes (r n : ℕ) : AnalyticAt ℝ (sliceModes r n) 0 := by
  unfold sliceModes
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro h _
  apply analyticAt_const.mul
  have hh : AnalyticAt ℝ (fun t : ℝ => Real.cos ((2*h.val+1)*Real.pi*t)) 0 := by fun_prop
  exact (Complex.ofRealCLM.analyticAt _).comp hh

theorem jet_kernel (k l : ℕ) :
    jet (kernel (k+l) k) =
      C ((k+l).choose k:ℂ) * jet (fun t : ℝ => (Real.sinc (Real.pi*t):ℂ)) *
      side (fun i => ((i:ℂ)+1)⁻¹) k * side (fun i => -((i:ℂ)+1)⁻¹) l := by
  rw [jet_congr (kernel_germ k l),jet_mul ((contDiffAt_const.mul smooth_sinc_pi).mul (smooth_invSide 1 k))
    (smooth_invSide (-1) l),jet_mul (contDiffAt_const.mul smooth_sinc_pi) (smooth_invSide 1 k),
    jet_const_mul,jet_invSide,jet_invSide]
  simp [div_eq_mul_inv]

theorem jet_finiteKernelRow (r n : ℕ) :
    jet (finiteKernelRow r n) =
      jet (fun t : ℝ => (Real.sinc (Real.pi*t):ℂ)) ^ r *
        PowerSeries.map (Rat.castHom ℂ) (alternatingSeries r n) := by
  unfold finiteKernelRow
  rw [jet_const_mul,jet_sum]
  · simp only [alternatingSeries,map_mul,map_pow,map_neg,map_one,map_row]
    rw [mul_left_comm]
    congr 1
    rw [row,Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have h : k+(2*n-k)=2*n := Nat.add_sub_of_le (mem_range_succ_iff.mp hk)
    have hh := jet_kernel k (2*n-k)
    rw [h] at hh
    rw [jet_const_mul,jet_pow (h ▸ kernel_smooth k (2*n-k)),hh]
    simp [reciprocalWeight,mul_pow]
    ring
  · intro k hk
    have h : k+(2*n-k)=2*n := Nat.add_sub_of_le (mem_range_succ_iff.mp hk)
    exact contDiffAt_const.mul ((h ▸ kernel_smooth k (2*n-k)).pow r)

end
end BinomialPowerSums.FourierJets
