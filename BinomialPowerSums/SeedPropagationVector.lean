import BinomialPowerSums.SeedPropagationPair
import BinomialPowerSums.SeedBesselProductContinuation

/-!
# Horizontal jet columns for actual logarithmic Bessel products

All pairs of members of the two canonical Bessel bases give horizontal
columns of the same polynomial system. The holomorphic pair singles
out the coordinate `(0,0)` at the origin.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Polynomial Finset SeedFactorialContinuation SeedBesselContinuation
  SeedBesselBasisContinuation SeedBesselProductContinuation

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

theorem euler_convolution (f g : LogSeries K) :
    eulerAction X (convolution f g) =
      convolution (eulerAction X f) g + convolution f (eulerAction X g) := by
  funext n
  simp only [eulerAction, convolution, map_sum, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun ij hij => ?_
  have he : (n : K) = (ij.1 : K) + (ij.2 : K) := by
    have hadd : ij.1 + ij.2 = n := by simpa using hij
    rw [← hadd, Nat.cast_add]
  rw [he]
  simp only [X_comp, action_add, action_C, action_X, derivative_mul, smul_eq_C_mul, map_add]
  ring

theorem shift_convolution_left (f g : LogSeries K) :
    convolution (shift 1 f) g = shift 1 (convolution f g) := by
  funext n
  cases n with
  | zero => simp [convolution, shift]
  | succ n =>
    rw [convolution, Finset.Nat.sum_antidiagonal_succ]
    simp [shift, convolution]

theorem shift_convolution_right (f g : LogSeries K) :
    convolution f (shift 1 g) = shift 1 (convolution f g) := by
  funext n
  cases n with
  | zero => simp [convolution, shift]
  | succ n =>
    rw [convolution, Finset.Nat.sum_antidiagonal_succ']
    simp [shift, convolution]

theorem euler_one (f : LogSeries K) : eulerAction (X^0) f = f := by
  funext n
  simp [eulerAction, action]

theorem jet_step {ε : K} {f : LogSeries K} (hf : BesselSolution (s+1) ε f)
    (a : Fin (s+1)) :
    eulerAction X (eulerAction (X^a.val) f) =
      if a+1 = 0 then ε • shift 1 (eulerAction (X^(a+1 : Fin (s+1)).val) f)
      else eulerAction (X^(a+1 : Fin (s+1)).val) f := by
  have he : eulerAction X (eulerAction (X^a.val) f) = eulerAction (X^(a.val+1)) f := by
    funext n
    rw [eulerAction, eulerAction, eulerAction, pow_succ', mul_comp, action_mul]
  rw [he]
  rcases eq_or_lt_of_le (Fin.le_last a) with ha | ha
  · subst a
    rw [Fin.last_add_one, if_pos rfl, Fin.val_zero, euler_one, Fin.val_last,
      (bessel_iff_euler_equation _ _ _).mp hf]
    funext n
    simp [shift, smul_ite]
  · rw [if_neg (Fin.add_one_pos a ha).ne', Fin.val_add_one_of_lt ha]

variable [CharZero K]

/-- A full horizontal column, one for each pair of local basis solutions. -/
def vector (ε : K) (a b : Fin (s+1)) (i : Index s) : LogSeries K :=
  convolution (eulerAction (X ^ i.1.val) (basisSeries (s+1) 1 a.val))
    (eulerAction (X ^ i.2.val) (basisSeries (s+1) ε b.val))

theorem vector_zero (ε : K) (a b : Fin (s+1)) :
    vector ε a b (0,0) = convolution (basisSeries (s+1) 1 a.val)
      (basisSeries (s+1) ε b.val) := by
  simp only [vector, Fin.val_zero, euler_one]

theorem vector_equation (ε : K) (a b : Fin (s+1)) (i : Index s) :
    eulerAction X (vector ε a b i) =
      ∑ j, (raise s ε j i • vector ε a b j + wrap s ε j i • shift 1 (vector ε a b j)) := by
  obtain ⟨u,v⟩ := i
  rw [column ε (vector ε a b) (fun j => shift 1 (vector ε a b j)) u v]
  simp only [vector, euler_convolution,
    jet_step (basisSeries_solution (1 : K) a.isLt), jet_step (basisSeries_solution ε b.isLt)]
  split_ifs <;> simp only [one_smul, convolution_smul_right,
    shift_convolution_left, shift_convolution_right]

theorem vector_initial (s : ℕ) (ε : K) (i : Index s) :
    vector ε 0 0 i 0 = if i = (0,0) then 1 else 0 := by
  have he (e : K) (j : Fin (s+1)) :
      eulerAction (X^j.val) (basisSeries (s+1) e 0) 0 =
      if j = 0 then 1 else 0 := by
    simp only [eulerAction, Nat.cast_zero, map_zero, add_zero, comp_X,
      basisSeries_initial, dividedPower_zero, action_X_pow]
    by_cases hj : j = 0
    · simp [hj]
    rw [if_neg hj]
    exact iterate_derivative_eq_zero (by
      rw [natDegree_one]
      exact Nat.pos_of_ne_zero
        (Fin.val_ne_zero_iff.mpr hj))
  simp only [vector, convolution, Finset.Nat.antidiagonal_zero, sum_singleton,
    Fin.val_zero, he, Prod.ext_iff]
  split_ifs <;> simp_all

end
end BinomialPowerSums.SeedPropagation.Pair
