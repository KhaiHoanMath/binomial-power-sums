import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-!
# Stationary points of the Laurent symbols

With `Z = ∏ᵢ zᵢ`, the signed complex symbol is
`∏ᵢ (1+zᵢ) (1+s/Z)`.  On the locus where the coordinates and the factors
`1+zᵢ` are nonzero, vanishing of all coordinate derivatives forces every
coordinate to have the same value, a root of `w^(d+1) = s`.
-/

namespace BinomialPowerSums.TorusSymbol

open Finset
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def symbol (s : ℂ) (z : ι → ℂ) : ℂ := (∏ j, (1 + z j)) * (1 + s / ∏ j, z j)

/-- Ordinary complex derivatives of the coordinate slices. -/
def Stationary (s : ℂ) (z : ι → ℂ) : Prop :=
  ∀ i, deriv (fun w : ℂ ↦ symbol s (Function.update z i w)) (z i) = 0

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_slice (a b s w : ℂ) (hb : b ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun y : ℂ ↦ (1+y)*a * (1+s/(y*b))) (a*(1-s/(w^2*b))) w := by
  have hu : HasDerivAt (fun y : ℂ ↦ 1+y) 1 w := by
    exact (hasDerivAt_id' w).const_add 1
  have hv : HasDerivAt (fun y : ℂ ↦ y*b) b w := by
    simpa using (hasDerivAt_id w).mul_const b
  convert (hu.mul_const a).fun_mul ((hasDerivAt_const w (1 : ℂ)).fun_add
    ((hasDerivAt_const w s).fun_div hv (mul_ne_zero hw hb))) using 1
  all_goals first | rfl | (simp; field_simp; ring)

private theorem slice_eq (s : ℂ) (z : ι → ℂ) (i : ι) (w : ℂ) :
    symbol s (Function.update z i w) =
      (1+w) * (∏ j ∈ univ.erase i, (1+z j)) *
      (1 + s / (w * ∏ j ∈ univ.erase i, z j)) := by
  have hfun : (fun j ↦ 1 + Function.update z i w j) =
      Function.update (fun j ↦ 1+z j) i (1+w) := by
    funext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  unfold symbol
  rw [hfun, prod_update_of_mem (mem_univ i), prod_update_of_mem (mem_univ i),
    sdiff_singleton_eq_erase]

private theorem hasDerivAt_coord (s : ℂ) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (i : ι) :
    HasDerivAt (fun w : ℂ ↦ symbol s (Function.update z i w))
      ((∏ j ∈ univ.erase i, (1+z j)) * (1 - s / (z i * ∏ j, z j))) (z i) := by
  simp_rw [slice_eq]
  have hB : (∏ j ∈ univ.erase i, z j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hz j
  convert hasDerivAt_slice _ _ _ _ hB (hz i) using 1
  rw [← mul_prod_erase univ z (mem_univ i)]
  ring

theorem coord_deriv (s : ℂ) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (i : ι) :
    deriv (fun w : ℂ ↦ symbol s (Function.update z i w)) (z i) =
      (∏ j ∈ univ.erase i, (1+z j)) * (1 - s / (z i * ∏ j, z j)) :=
  (hasDerivAt_coord s z hz i).deriv

/-- Vanishing of the real derivatives obtained by rotating the coordinates one
at a time. For tuples of unit complex numbers these are the coordinate
directions of the real torus. -/
def AngularStationary (s : ℂ) (z : ι → ℂ) : Prop :=
  ∀ i, deriv (fun θ : ℝ ↦ symbol s (Function.update z i (z i * Complex.exp (θ * Complex.I)))) 0 = 0

/-- The angular derivative is the ordinary coordinate derivative multiplied
by the tangent vector of rotation. -/
theorem angular_hasDerivAt (s : ℂ) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (i : ι) :
    HasDerivAt (fun θ : ℝ ↦ symbol s (Function.update z i (z i * Complex.exp (θ * Complex.I))))
      (((∏ j ∈ univ.erase i, (1+z j)) * (1 - s / (z i * ∏ j, z j))) * (z i * Complex.I)) 0 := by
  let v := (∏ j ∈ univ.erase i, (1+z j)) * (1 - s / (z i * ∏ j, z j))
  have h : HasDerivAt (fun w : ℂ ↦ symbol s (Function.update z i w)) v (z i) :=
    hasDerivAt_coord s z hz i
  have hrot : HasDerivAt (fun u : ℂ ↦ z i * Complex.exp (u * Complex.I)) (z i * Complex.I) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const Complex.I).cexp.const_mul (z i))
  have hc := h.comp_of_eq (0 : ℂ) hrot (by simp)
  have hr : HasDerivAt (fun θ : ℝ ↦ symbol s (Function.update z i (z i * Complex.exp (θ * Complex.I))))
      (v * (z i * Complex.I)) 0 := hc.comp_ofReal
  exact hr

theorem angular_deriv (s : ℂ) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (i : ι) :
    deriv (fun θ : ℝ ↦ symbol s (Function.update z i (z i * Complex.exp (θ * Complex.I)))) 0 =
    ((∏ j ∈ univ.erase i, (1+z j)) * (1 - s / (z i * ∏ j, z j))) * (z i * Complex.I) :=
  (angular_hasDerivAt s z hz i).deriv

theorem angularStationary_iff (s : ℂ) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) :
    AngularStationary s z ↔ Stationary s z := by
  unfold AngularStationary Stationary
  apply forall_congr'
  intro i
  rw [angular_deriv s z hz, coord_deriv s z hz, mul_eq_zero, or_iff_left (mul_ne_zero (hz i) Complex.I_ne_zero)]

theorem stationary_iff_equations (s : ℂ) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (ha : ∀ i, 1 + z i ≠ 0) :
    Stationary s z ↔ ∀ i, z i * (∏ j, z j) = s := by
  unfold Stationary
  apply forall_congr'
  intro i
  have hB : (∏ j, z j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hz j
  have hA : (∏ j ∈ univ.erase i, (1+z j)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ ha j
  rw [coord_deriv s z hz i, mul_eq_zero, or_iff_right hA, sub_eq_zero,
    eq_div_iff (mul_ne_zero (hz i) hB), one_mul]

/-- Off the zero locus, the critical coordinates are exactly the constant tuples
whose common entry is a signed root of unity when `s = ±1`. -/
theorem stationary_iff_diagonal [Nonempty ι] (s : ℂ) (z : ι → ℂ)
    (hz : ∀ i, z i ≠ 0) (ha : ∀ i, 1 + z i ≠ 0) :
    Stationary s z ↔ ∃ w : ℂ, (∀ i, z i = w) ∧ w^(Fintype.card ι+1) = s := by
  rw [stationary_iff_equations s z hz ha]
  constructor
  · intro h
    let i₀ : ι := Classical.choice ‹Nonempty ι›
    have hB : (∏ j, z j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hz j
    have hconst (i : ι) : z i = z i₀ := mul_right_cancel₀ hB ((h i).trans (h i₀).symm)
    refine ⟨z i₀, hconst, ?_⟩
    have hp : (∏ j, z j) = (z i₀) ^ (Fintype.card ι) := by
      calc
        _ = ∏ _j : ι, z i₀ := prod_congr rfl fun j _ ↦ hconst j
        _ = _ := by simp
    simpa [hp, pow_succ, mul_comm] using h i₀
  · rintro ⟨w,hw,hs⟩ i
    simpa [hw, pow_succ, mul_comm] using hs

omit [DecidableEq ι] in
theorem symbol_diagonal (s w : ℂ) (hw : w ≠ 0) (hs : w^(Fintype.card ι+1) = s) :
    symbol s (fun _ : ι ↦ w) = (1+w)^(Fintype.card ι+1) := by
  have hdiv : s / w^(Fintype.card ι) = w := by
    apply (div_eq_iff (pow_ne_zero _ hw)).mpr
    rw [← hs, pow_succ, mul_comm]
  simp [symbol, hdiv, pow_succ]

end
end BinomialPowerSums.TorusSymbol
