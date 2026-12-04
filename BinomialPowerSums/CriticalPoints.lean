import BinomialPowerSums.TorusHessian
import BinomialPowerSums.TorusSpectrum
import BinomialPowerSums.SpectralIdentification

/-! # The nonzero critical values of the ordinary and alternating torus symbols -/

namespace BinomialPowerSums.TorusSymbol

open Complex Finset
open BinomialPowerSums.Characteristic BinomialPowerSums.Spectra
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The alternating symbol is the square of `S₋ / I`. -/
def alternatingSymbol (z : ι → ℂ) : ℂ := -((symbol (-1) z) ^ 2)

def alternatingGradient (z : ι → ℂ) (i : ι) : ℂ :=
  deriv (fun θ : ℝ ↦ alternatingSymbol (rotate z i θ)) 0

def alternatingHessian (z : ι → ℂ) (i j : ι) : ℂ :=
  deriv (fun θ : ℝ ↦ alternatingGradient (rotate z j θ) i) 0

omit [Fintype ι] in
@[simp] private theorem rotate_zero (z : ι → ℂ) (i : ι) : rotate z i 0 = z := by
  simp [rotate]

private theorem hasDerivAt_rotate (s : ℂ) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (i : ι) :
    HasDerivAt (fun θ : ℝ ↦ symbol s (rotate z i θ)) (angularGradient s z i) 0 := by
  exact (angular_hasDerivAt s z hz i).differentiableAt.hasDerivAt

theorem alternatingGradient_eq (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (i : ι) :
    alternatingGradient z i = -2 * (symbol (-1) z * angularGradient (-1) z i) := by
  have h := ((hasDerivAt_rotate (-1) z hz i).fun_pow 2).neg
  calc
    _ = -(↑(2 : ℕ) * symbol (-1) (rotate z i 0) ^ (2-1 : ℕ) * angularGradient (-1) z i) := h.deriv
    _ = _ := by simp; ring

private theorem alternating_stationary_iff (z : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (hn : alternatingSymbol z ≠ 0) :
    (∀ i, alternatingGradient z i = 0) ↔ AngularStationary (-1) z := by
  have hS : symbol (-1) z ≠ 0 := by intro h; simp [alternatingSymbol, h] at hn
  unfold AngularStationary
  apply forall_congr'
  intro i
  rw [alternatingGradient_eq z hz]
  simp [hS, angularGradient, rotate]

/-- At a stationary point the squared symbol has twice the normalized Hessian
of the unsquared symbol. -/
theorem alternating_normalized_hessian {w : ℂ} (hn : ‖w‖ = 1) (ha : 1+w ≠ 0)
    (hs : w^(Fintype.card ι+1) = -1) (i j : ι) :
    alternatingHessian (fun _ : ι ↦ w) i j / alternatingSymbol (fun _ : ι ↦ w) =
      (((-2 / ‖1+w‖^2) * (if i=j then 2 else 1) : ℝ) : ℂ) := by
  let z : ι → ℂ := fun _ ↦ w
  have hw : w ≠ 0 := by intro h; simp [h] at hn
  have hz (l : ι) : z l ≠ 0 := hw
  have hS : symbol (-1) z ≠ 0 := by
    rw [show symbol (-1) z = (1+w)^(Fintype.card ι+1) from symbol_diagonal _ _ hw hs]
    exact pow_ne_zero _ ha
  have hz' (θ : ℝ) (l : ι) : rotate z j θ l ≠ 0 := by
    by_cases h : l=j <;> simp [rotate, z, hw, exp_ne_zero, h, Function.update_of_ne]
  have hG : angularGradient (-1) z i = 0 := by
    have hS' : Stationary (-1) z := (stationary_iff_equations _ _ hz (fun _ ↦ ha)).mpr
      (fun l ↦ by simpa [z, pow_succ, mul_comm] using hs)
    exact (angularStationary_iff _ _ hz).mpr hS' i
  have hG' : HasDerivAt (fun θ : ℝ ↦ angularGradient (-1) (rotate z j θ) i)
      (angularHessian (-1) z i j) 0 :=
    (hasDerivAt_angularGradient_diagonal hw hs i j).differentiableAt.hasDerivAt
  have hd := ((hasDerivAt_rotate (-1) z hz j).fun_mul hG').const_mul (-2 : ℂ)
  have he : alternatingHessian z i j = -2 * (symbol (-1) z * angularHessian (-1) z i j) := by
    unfold alternatingHessian
    simp_rw [alternatingGradient_eq _ (hz' _)]
    simpa [rotate_zero, hG] using hd.deriv
  change alternatingHessian z i j / alternatingSymbol z = _
  rw [he]
  calc
    _ = 2 * (angularHessian (-1) z i j / symbol (-1) z) := by
      unfold alternatingSymbol
      field_simp
    _ = _ := by rw [normalized_angularHessian hn ha hs]; push_cast; ring

/-- The nonzero ordinary critical values are exactly the `λ`-values. -/
theorem ordinary_critical_values (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ℂ) :
    (x ≠ 0 ∧ ∃ z : ι → ℂ, (∀ i, ‖z i‖ = 1) ∧ AngularStationary 1 z ∧ symbol 1 z = x) ↔
    ∃ k : Fin ((Fintype.card ι+1+1)/2), (ordinaryValue (Fintype.card ι+1) k : ℂ) = x := by
  have H := (stationary_values ι 1 1 (by norm_num) 1 (by decide) x).symm
  simpa using H.trans (by simpa using (mem_ordinary_spectrum_iff
    (show 0 < Fintype.card ι+1 by omega) x))

/-- The nonzero critical values of `Q²` are exactly the `ν`-values. -/
theorem alternating_critical_values (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ℂ) :
    (x ≠ 0 ∧ ∃ z : ι → ℂ, (∀ i, ‖z i‖ = 1) ∧ (∀ i, alternatingGradient z i = 0) ∧
      alternatingSymbol z = x) ↔
    ∃ k : Fin ((Fintype.card ι+1)/2), (alternatingValue (Fintype.card ι+1) k : ℂ) = x := by
  have H := (stationary_values ι (-1) (-1) (by norm_num) 2 (by decide) x).symm
  rw [← mem_alternating_spectrum_iff (show 0 < Fintype.card ι+1 by omega)]
  rw [Nat.mul_comm 2 (Fintype.card ι+1)]
  refine Iff.trans ?_ H
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
  constructor
  · rintro ⟨hx,z,hn,hg,hv⟩
    have hz (i) : z i ≠ 0 := by intro h; simpa [h] using hn i
    exact ⟨hx,z,hn,(alternating_stationary_iff z hz (hv ▸ hx)).mp hg,hv⟩
  · rintro ⟨hx,z,hn,hg,hv⟩
    have hz (i) : z i ≠ 0 := by intro h; simpa [h] using hn i
    have ha : alternatingSymbol z = x := hv
    exact ⟨hx,z,hn,(alternating_stationary_iff z hz (ha ▸ hx)).mpr hg,ha⟩

end
end BinomialPowerSums.TorusSymbol
