import BinomialPowerSums.GeometricObstructionIndicial
import BinomialPowerSums.SeedJetEvaluation

/-!
# Composition and detection of proper right factors

Distribute two polynomial Euler operators, translating each left symbol
by the shift contributed by the right symbol. On a full space of formal
logarithmic solutions, a left factor of smaller order cannot annihilate
the image of an injective right factor.
-/

namespace BinomialPowerSums.SeedPropagation

open SeedIndicialBound SeedFactorialContinuation Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] {d e : ℕ}

/-- The linear action of a polynomial Euler operator. -/
def evaluate (P : Fin (d+1) → K[X]) : Module.End K (LogSeries K) where
  toFun := applyOperator P
  map_add' f g := by
    funext n
    simp only [applyOperator, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ n <;> simp [shift, hi, eulerAction]
  map_smul' a f := by
    funext n
    simp only [applyOperator, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ n <;> simp [shift, hi, eulerAction]

theorem euler_shift (q p : K[X]) (i j : ℕ) (f : LogSeries K) :
    shift i (eulerAction q (shift j (eulerAction p f))) =
      shift (i+j) (eulerAction (q.comp (X+C (j : K)) * p) f) := by
  funext n
  by_cases hn : i+j ≤ n
  · have hc : ((n-i-j : ℕ) : K) + (j : K) = ((n-i : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : j ≤ n-i), sub_add_cancel]
    simp only [shift, if_pos (by omega : i ≤ n), if_pos (by omega : j ≤ n-i),
      if_pos hn, eulerAction, ← Nat.sub_sub, mul_comp, comp_assoc,
      add_comp, X_comp, C_comp, add_assoc, ← map_add, hc, action_mul]
  · by_cases hi : i ≤ n
    · simp [shift, hi, hn, show ¬ j ≤ n-i by omega, eulerAction]
    · simp [shift, hi, hn]

theorem shift_sum {J : Type*} [Fintype J] (i : ℕ) (f : J → LogSeries K) :
    shift i (∑ j, f j) = ∑ j, shift i (f j) := by
  funext n
  by_cases hi : i ≤ n <;> simp [shift, hi, Finset.sum_apply]

theorem row_sum {J : Type*} [Fintype J] (p : J → K[X]) (f : LogSeries K) :
    eulerAction (∑ j, p j) f = ∑ j, eulerAction (p j) f := by
  funext n
  simp only [eulerAction, Polynomial.sum_comp, action, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]

/-- Coefficients in the normal form of `Q ∘ P`. -/
def compose (Q : Fin (e+1) → K[X]) (P : Fin (d+1) → K[X]) (k : Fin (e+d+1)) : K[X] :=
  ∑ i, ∑ j, if i.val+j.val = k.val then (Q i).comp (X+C (j.val : K)) * P j else 0

theorem as_sum (P : Fin (d+1) → K[X]) (f : LogSeries K) :
    applyOperator P f = ∑ j, shift j.val (eulerAction (P j) f) := by
  funext n
  simp only [applyOperator, Finset.sum_apply]

theorem composition (Q : Fin (e+1) → K[X]) (P : Fin (d+1) → K[X]) (f : LogSeries K) :
    applyOperator (compose Q P) f = applyOperator Q (applyOperator P f) := by
  rw [as_sum, as_sum Q, as_sum P]
  simp only [compose, row_sum, shift_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : eulerAction (Q i) (∑ j, shift j.val (eulerAction (P j) f)) =
      ∑ j, eulerAction (Q i) (shift j.val (eulerAction (P j) f)) := by
    funext n
    simp only [eulerAction, Finset.sum_apply, map_sum]
  rw [he, shift_sum, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let k : Fin (e+d+1) := ⟨i.val+j.val, by omega⟩
  rw [sum_eq_single k]
  · rw [if_pos (show i.val+j.val = k.val from rfl), euler_shift]
  · intro l _ hl
    rw [if_neg (show i.val+j.val ≠ l.val from fun h => hl (Fin.ext h.symm))]
    funext n
    simp [shift, eulerAction, action]
  · exact fun h => (h (mem_univ _)).elim

/-- Two-way transfer of annihilators between one seed and each nonzero
member of the candidate full logarithmic solution space. -/
structure CommonEquations (f : LogSeries K) (W : Submodule K (LogSeries K)) : Prop where
  forward : ∀ {d : ℕ} (P : Fin (d+1) → K[X]), applyOperator P f = 0 → W ≤ solutionSpace P
  backward : ∀ {d : ℕ} (P : Fin (d+1) → K[X]) (w : LogSeries K),
    w ∈ W → w ≠ 0 → applyOperator P w = 0 → applyOperator P f = 0

/-- If a left factor of order less than the solution rank kills the image
of the seed under the right factor, the right factor already kills the seed. -/
theorem CommonEquations.factor [CharZero K] {f : LogSeries K} {W : Submodule K (LogSeries K)}
    (h : CommonEquations f W) {m : ℕ} (hm : m < Module.finrank K W)
    (Q : Fin (e+1) → K[X]) (hQ : Q ≠ 0) (hd : ∀ i, (Q i).natDegree ≤ m)
    (P : Fin (d+1) → K[X]) (hQP : applyOperator Q (applyOperator P f) = 0) :
    applyOperator P f = 0 := by
  have hall := h.forward (compose Q P) ((composition Q P f).trans hQP)
  let F : W →ₗ[K] solutionSpace Q :=
    ((evaluate P).comp W.subtype).codRestrict _ (fun w => by
      change applyOperator Q (applyOperator P w.val) = 0
      rw [← composition]
      exact hall w.prop)
  by_contra hne
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    by_contra hne'
    exact hne (h.backward P w.val w.prop (fun hz => hne' (Subtype.ext hz)) (congrArg Subtype.val hw))
  obtain ⟨hfin, hb⟩ := dimension_bound hQ hd
  exact hm.not_ge ((LinearMap.finrank_le_finrank_of_injective hi).trans hb)

end
end BinomialPowerSums.SeedPropagation
