import BinomialPowerSums.SeedJetEvaluation
import BinomialPowerSums.SeedPropagationOperator

/-!
# Propagating an Euler equation from one solution vector

The logarithmic evaluation kernel is saturated since the forward shift is
injective. Its stability comes from the jet equations. The distinguished
constant coefficient detects the cyclic coordinate of every constant row.
-/

namespace BinomialPowerSums.SeedJetEvaluation

open Polynomial SeedFactorialContinuation SeedPropagation Matrix
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]
variable {A B : Matrix ι ι K} {H : ι → LogSeries K}

def Horizontal (A B : Matrix ι ι K) (H : ι → LogSeries K) : Prop :=
  ∀ i, eulerAction X (H i) = ∑ j, (A j i • H j + B j i • shift 1 (H j))

theorem Horizontal.evaluate (h : Horizontal A B H) (p : ι → K[X]) :
    value H (connection A B p) = delta (value H p) := by
  have hδ (i) : delta (H i) = ∑ j, (A j i • H j + B j i • move (H j)) := h i
  change (∑ k, act (connection A B p k) (H k)) = delta (∑ i, act (p i) (H i))
  rw [map_sum]
  simp only [connection,map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply,
    delta_act,hδ,Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (C _),map_mul,Module.End.mul_apply,act_C]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm X,mul_comm (C _),mul_assoc,map_mul,Module.End.mul_apply,
      map_mul,Module.End.mul_apply,act_C,act_X,map_smul]

theorem Horizontal.stable (h : Horizontal A B H) : Stable A B (relations H) where
  saturated p hp := by
    change value H (X • p) = 0 at hp
    rw [value_smul,act_X] at hp
    exact move_injective (hp.trans (map_zero move).symm)
  closed p hp := by
    change value H p = 0 at hp
    change value H (connection A B p) = 0
    rw [h.evaluate,hp,map_zero]

variable [DecidableEq ι]

theorem Horizontal.operator (h : Horizontal A B H) (i : ι) {d : ℕ}
    (Q : Fin (d+1) → K[X]) :
    value H (operatorRow A B i Q) = applyOperator Q (H i) := by
  have hi (n : ℕ) : value H ((connection A B)^[n] (Pi.single i 1)) =
      delta^[n] (H i) := by
    induction n with
    | zero => exact value_single H i
    | succ n ih =>
      rw [Function.iterate_succ_apply',h.evaluate,ih,Function.iterate_succ_apply']
  rw [operatorRow,map_sum]
  have he : applyOperator Q (H i) = ∑ j : Fin (d+1), shift j.val (eulerAction (Q j) (H i)) := by
    funext n
    simp only [applyOperator,Finset.sum_apply]
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  rw [value_smul,act_X_pow]
  simp only [Polynomial.sum,map_sum,value_smul,act_C,hi,euler_expansion]

theorem initial_detects (i : ι) (hi : ∀ j, H j 0 = if j = i then 1 else 0)
    (c : ι → K) (hc : (fun j => C (c j)) ∈ relations H) : c i = 0 := by
  change (∑ j, act (C (c j)) (H j)) = 0 at hc
  have hh := congrFun hc 0
  simp [act_C,Finset.sum_apply,hi,smul_ite] at hh
  exact hh

/-- Any equation on the normalized vector holds on every horizontal vector. -/
theorem propagate [LinearOrder K] [IsStrictOrderedRing K] {g : ι → ℕ} {r : ℕ}
    (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (h : Horizontal A B H) (i : ι) (hi : ∀ j, H j 0 = if j = i then 1 else 0)
    {d : ℕ} (Q : Fin (d+1) → K[X]) (hp : applyOperator Q (H i) = 0)
    {G : ι → LogSeries K} (hG : Horizontal A B G) :
    applyOperator Q (G i) = 0 := by
  have hz := h.stable.operatorRow_zero hg hn i (initial_detects i hi) Q
    ((h.operator i Q).trans hp)
  rw [← hG.operator,hz,map_zero]

end
end BinomialPowerSums.SeedJetEvaluation
