import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# The two real spectra

The ordinary spectrum samples the even multiples of π/(2r) and the alternating
spectrum the odd multiples. Strict separation on the open half-quadrant is the
root-counting part of the recurrence lower bound in §3.
-/

namespace BinomialPowerSums.Spectra

open Polynomial

noncomputable section

def angle (r j : ℕ) : ℝ := j * (Real.pi / (2 * (r : ℝ)))

/-- The signed value λ at the ordinary representative indexed by k. -/
def ordinaryValue (r k : ℕ) : ℝ := (-1 : ℝ) ^ k * (2 * Real.cos (angle r (2*k))) ^ r

/-- The value ν of the squared alternating symbol at the representative indexed by h. -/
def alternatingValue (r h : ℕ) : ℝ := (2 * Real.cos (angle r (2*h+1))) ^ (2*r)

theorem ordinaryValue_eq (r k : ℕ) :
    ordinaryValue r k = (-1 : ℝ)^k * (2 * Real.cos (Real.pi * k / r))^r := by
  simp only [ordinaryValue, angle, Nat.cast_mul, Nat.cast_ofNat]
  congr 4 <;> ring

theorem alternatingValue_eq (r h : ℕ) :
    alternatingValue r h = (2 * Real.cos (((2:ℝ)*h+1)*Real.pi / (2*r)))^(2*r) := by
  simp only [alternatingValue, angle, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  congr 3 <;> ring

private theorem angle_bounds {r j : ℕ} (hj : j < r) :
    0 ≤ angle r j ∧ angle r j < Real.pi / 2 := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hs : 0 < Real.pi / (2 * (r : ℝ)) := div_pos Real.pi_pos (by positivity)
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) hs.le
  · calc
      angle r j < r * (Real.pi / (2 * (r : ℝ))) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hj) hs
      _ = Real.pi / 2 := by field_simp; ring

private theorem amplitude_pos {r j : ℕ} (hj : j < r) : 0 < 2 * Real.cos (angle r j) := by
  obtain ⟨ha, hb⟩ := angle_bounds hj
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb⟩)

private theorem amplitude_pow_lt {r i j d : ℕ} (hij : i < j) (hj : j < r) (hd : 0 < d) :
    (2 * Real.cos (angle r j)) ^ d < (2 * Real.cos (angle r i)) ^ d := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hs : 0 < Real.pi / (2 * (r : ℝ)) := div_pos Real.pi_pos (by positivity)
  have ha : angle r i < angle r j := mul_lt_mul_of_pos_right (by exact_mod_cast hij) hs
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
    (angle_bounds (hij.trans hj)).1 (angle_bounds hj).2.le ha
  exact pow_lt_pow_left₀ (by linarith) (amplitude_pos hj).le hd.ne'

theorem ordinaryValue_ne_zero (r : ℕ) (k : Fin ((r+1)/2)) :
    ordinaryValue r k ≠ 0 := by
  have hk := k.isLt
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (amplitude_pos (by omega)).ne')

theorem alternatingValue_pos (r : ℕ) (h : Fin (r/2)) : 0 < alternatingValue r h := by
  have hh := h.isLt
  exact pow_pos (amplitude_pos (by omega)) _

theorem ordinary_abs_strictAnti (r : ℕ) :
    StrictAnti (fun k : Fin ((r+1)/2) => |ordinaryValue r k|) := by
  intro k l h
  have hkl : k.val < l.val := h
  have hl := l.isLt
  have hk' : 2*k.val < r := by omega
  have hl' : 2*l.val < r := by omega
  simpa [ordinaryValue, abs_mul, abs_pow, abs_of_pos (amplitude_pos hk'),
    abs_of_pos (amplitude_pos hl')] using
    amplitude_pow_lt (r := r) (i := 2*k.val) (j := 2*l.val) (d := r)
      (by omega) hl' (by omega)

theorem alternating_strictAnti (r : ℕ) :
    StrictAnti (fun h : Fin (r/2) => alternatingValue r h) := by
  intro k l h
  have hkl : k.val < l.val := h
  have hl := l.isLt
  exact amplitude_pow_lt (by omega) (by omega) (by omega)

theorem ordinary_injective (r : ℕ) :
    Function.Injective (fun k : Fin ((r+1)/2) => ordinaryValue r k) := by
  intro a b hab
  exact (ordinary_abs_strictAnti r).injective (congrArg abs hab)

/-- The complex characteristic polynomial must have at least as many degrees as
the distinct ordinary values at which it vanishes. -/
theorem ordinary_root_bound (r : ℕ) (p : ℂ[X]) (hp : p ≠ 0)
    (hv : ∀ k : Fin ((r+1)/2), p.eval (ordinaryValue r k : ℂ) = 0) :
    (r+1)/2 ≤ p.natDegree := by
  by_contra! h
  apply hp
  apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (Complex.ofReal_injective.comp (ordinary_injective r)) hv
  simpa using h

theorem alternating_root_bound (r : ℕ) (p : ℂ[X]) (hp : p ≠ 0)
    (hv : ∀ k : Fin (r/2), p.eval (alternatingValue r k : ℂ) = 0) :
    r/2 ≤ p.natDegree := by
  by_contra! h
  apply hp
  apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (Complex.ofReal_injective.comp (alternating_strictAnti r).injective) hv
  simpa using h

end
end BinomialPowerSums.Spectra
