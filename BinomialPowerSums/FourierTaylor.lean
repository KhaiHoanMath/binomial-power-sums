import BinomialPowerSums.Companions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Normalized Taylor coefficients of the real deformation parameter -/

namespace BinomialPowerSums.FourierTaylor

open Finset Filter PowerSeries
open scoped Topology

noncomputable section

/-- The Taylor series at the origin of a complex-valued function of one real variable. -/
def jet (f : ℝ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun d ↦ iteratedDeriv d f 0 / d.factorial)

@[simp] theorem coeff_jet (f : ℝ → ℂ) (d : ℕ) :
    PowerSeries.coeff d (jet f) = iteratedDeriv d f 0 / d.factorial := by simp [jet]

theorem jet_congr {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  ext d
  simp only [coeff_jet, h.iteratedDeriv_eq]

theorem jet_const (c : ℂ) : jet (fun _ => c) = C c := by
  ext d
  cases d <;> simp [iteratedDeriv_const,coeff_C]

theorem jet_add {f g : ℝ → ℂ} (hf : ContDiffAt ℝ ⊤ f 0) (hg : ContDiffAt ℝ ⊤ g 0) :
    jet (fun x => f x + g x) = jet f + jet g := by
  ext d
  simp [iteratedDeriv_fun_add (hf.of_le (mod_cast le_top)) (hg.of_le (mod_cast le_top)), add_div]

theorem jet_mul {f g : ℝ → ℂ} (hf : ContDiffAt ℝ ⊤ f 0) (hg : ContDiffAt ℝ ⊤ g 0) :
    jet (fun x => f x * g x) = jet f * jet g := by
  ext d
  rw [coeff_jet, iteratedDeriv_fun_mul (hf.of_le (mod_cast le_top)) (hg.of_le (mod_cast le_top)),
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  simp only [coeff_jet]
  have h : (d.choose i : ℂ) * i.factorial * (d-i).factorial = d.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)
  have h₁ : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₂ : ((d-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₃ : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (d-i) g 0) * h

theorem jet_pow {f : ℝ → ℂ} (hf : ContDiffAt ℝ ⊤ f 0) (r : ℕ) :
    jet (fun x => f x^r) = jet f^r := by
  induction r with
  | zero => simp [jet_const]
  | succ r ih =>
    simp only [pow_succ]
    rw [jet_mul (hf.pow r) hf, ih]

theorem jet_const_mul (c : ℂ) (f : ℝ → ℂ) :
    jet (fun x => c*f x) = C c * jet f := by
  ext d
  simp [mul_div_assoc]

theorem jet_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, ContDiffAt ℝ ⊤ (f i) 0) :
    jet (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, jet (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jet_const]
  | insert a S ha ih =>
    simp only [sum_insert ha]
    rw [jet_add (hf _ (mem_insert_self ..)) (ContDiffAt.sum fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

theorem analytic_sinc_pi : AnalyticAt ℝ (fun t : ℝ => (Real.sinc (Real.pi*t) : ℂ)) 0 := by
  have hs : AnalyticAt ℝ Real.sinc 0 := by
    obtain ⟨p,hp⟩ := (Real.analyticAt_sin : AnalyticAt ℝ Real.sin 0)
    rw [Real.sinc_eq_dslope]
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have h : AnalyticAt ℝ (fun t : ℝ => Real.sinc (Real.pi*t)) 0 :=
    (show AnalyticAt ℝ Real.sinc (Real.pi*0) by simpa using hs).comp (by fun_prop)
  exact (Complex.ofRealCLM.analyticAt _).comp h

theorem smooth_sinc_pi : ContDiffAt ℝ ⊤ (fun t : ℝ => (Real.sinc (Real.pi*t) : ℂ)) 0 :=
  analytic_sinc_pi.contDiffAt

end
end BinomialPowerSums.FourierTaylor
