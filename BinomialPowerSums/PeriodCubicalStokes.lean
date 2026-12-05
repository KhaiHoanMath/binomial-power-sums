import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp

/-! # Stokes' formula for the rectangular parameter chain

The face of an n-form is evaluated on the standard basis with its normal
coordinate omitted. In angular variables opposite faces of a periodic pullback
coincide; in interval coordinates a relative primitive vanishes on both faces.
-/

open MeasureTheory Set
open scoped BigOperators

namespace BinomialPowerSums.HarmonicPeriods

noncomputable section

abbrev BoxParameter (n : ℕ) := Fin n → ℝ
abbrev BoxForm (n : ℕ) := BoxParameter (n+1) →
  BoxParameter (n+1) [⋀^Fin n]→L[ℝ] ℂ

def coordinateFrame {n : ℕ} (i : Fin n) : BoxParameter n := Pi.single i 1

/-- Stokes' formula with the orientation induced by the ordered coordinates. -/
theorem integral_exteriorDerivative_box {n : ℕ} (ω : BoxForm n)
    (a b : BoxParameter (n+1)) (hab : a ≤ b)
    (hs : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 ω x) :
    (∫ x in Icc a b, extDeriv ω x coordinateFrame) =
    ∑ i : Fin (n+1), (
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (-1 : ℤ)^i.val • ω (i.insertNth (b i) x) (i.removeNth coordinateFrame)) -
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (-1 : ℤ)^i.val • ω (i.insertNth (a i) x) (i.removeNth coordinateFrame)) := by
  let f (i : Fin (n+1)) (x : BoxParameter (n+1)) :=
    (-1 : ℤ)^i.val • ω x (i.removeNth coordinateFrame)
  have cf (i : Fin (n+1)) (x : BoxParameter (n+1)) (hx : x ∈ Icc a b) :
      ContDiffAt ℝ 1 (f i) x := by
    exact ((ContinuousAlternatingMap.apply ℝ _ ℂ (i.removeNth coordinateFrame)).contDiff.contDiffAt.comp x
      (hs x hx)).const_smul _
  have hD (x : BoxParameter (n+1)) (hx : x ∈ Icc a b) :
      extDeriv ω x coordinateFrame = ∑ i, fderiv ℝ (f i) x (coordinateFrame i) := by
    rw [extDeriv_apply (hs x hx).differentiableAt_one]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [fderiv_fun_const_smul (DifferentiableAt.continuousAlternatingMap_apply_const
      (hs x hx).differentiableAt_one _) _]
    rfl
  have hI : IntegrableOn (fun x ↦ ∑ i, fderiv ℝ (f i) x (coordinateFrame i)) (Icc a b) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply continuousOn_finsetSum
    intro i _ x hx
    exact ((cf i x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const |>.continuousWithinAt
  rw [setIntegral_congr_fun measurableSet_Icc hD]
  apply integral_divergence_of_hasFDerivAt_off_countable' a b hab f
    (fun i x ↦ fderiv ℝ (f i) x) ∅ Set.countable_empty
  · exact fun i x hx ↦ (cf i x hx).continuousAt.continuousWithinAt
  · intro x hx i
    have hbox : x ∈ Icc a b := ⟨fun j ↦ (hx.1 j (mem_univ _)).1.le,
                                  fun j ↦ (hx.1 j (mem_univ _)).2.le⟩
    exact (cf i x hbox).differentiableAt_one.hasFDerivAt
  · exact hI

/-- Exact forms integrate to zero when every pair of opposite faces has equal
tangential traces. This covers both periodic and relative coordinates. -/
theorem integral_exteriorDerivative_box_eq_zero {n : ℕ} (ω : BoxForm n)
    (a b : BoxParameter (n+1)) (hab : a ≤ b)
    (hs : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 ω x)
    (hface : ∀ (i : Fin (n+1)) (x : BoxParameter n),
      x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
      ω (i.insertNth (b i) x) (i.removeNth coordinateFrame) =
      ω (i.insertNth (a i) x) (i.removeNth coordinateFrame)) :
    (∫ x in Icc a b, extDeriv ω x coordinateFrame) = 0 := by
  rw [integral_exteriorDerivative_box ω a b hab hs]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc ?_)
  intro x hx
  exact congrArg (((-1 : ℤ)^i.val) • ·) (hface i x hx)

/-- Stokes on the normalized torus–cube parameter box. A full turn in an
angular coordinate preserves the pulled-back form. In each interval coordinate
the two relative faces have zero tangential restriction. -/
theorem integral_exteriorDerivative_torus_cube_eq_zero {n : ℕ} (ω : BoxForm n)
    (angular : Finset (Fin (n+1)))
    (hs : ∀ x ∈ Icc (0 : BoxParameter (n+1)) 1, ContDiffAt ℝ 1 ω x)
    (hperiod : ∀ i ∈ angular, ∀ x : BoxParameter (n+1),
      ω (x + coordinateFrame i) = ω x)
    (hrelative : ∀ i ∉ angular, ∀ x ∈ Icc (0 : BoxParameter n) 1,
      ω (i.insertNth 0 x) (i.removeNth coordinateFrame) = 0 ∧
      ω (i.insertNth 1 x) (i.removeNth coordinateFrame) = 0) :
    (∫ x in Icc (0 : BoxParameter (n+1)) 1, extDeriv ω x coordinateFrame) = 0 := by
  apply integral_exteriorDerivative_box_eq_zero ω 0 1 (fun _ ↦ zero_le_one) hs
  intro i x hx
  change ω (i.insertNth 1 x) (i.removeNth coordinateFrame) =
    ω (i.insertNth 0 x) (i.removeNth coordinateFrame)
  by_cases hi : i ∈ angular
  · have hshift : i.insertNth 1 x = i.insertNth 0 x + coordinateFrame i := by
      funext j
      obtain rfl | hji := eq_or_ne j i
      · simp [coordinateFrame]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [coordinateFrame]
    rw [hshift, hperiod i hi]
  · obtain ⟨hback, hfront⟩ := hrelative i hi x hx
    exact hfront.trans hback.symm

end

end BinomialPowerSums.HarmonicPeriods
