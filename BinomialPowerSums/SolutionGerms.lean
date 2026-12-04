import BinomialPowerSums.Recurrences
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Germ.Basic

/-!
# Dimension and bases of solution germs

The chosen nonsingular tail is indexed starting at zero. The solutions of a
normalized linear recurrence of width `d` form a vector space identified by
evaluation with the `d` consecutive initial values. For reversible transitions
the same description applies to germs, each of which has a unique exact
representative on the tail.
-/

namespace BinomialPowerSums.Recurrence

open Filter
open scoped BigOperators

variable {K : Type*} [Field K] {d : ℕ}

/-- A linear normalized recurrence, with time-dependent coefficients. -/
abbrev LinearRule (K : Type*) [Field K] (d : ℕ) :=
  ℕ → (Fin d → K) →ₗ[K] K

/-- The subspace of sequences satisfying the recurrence at every index. -/
def exactSpace (R : LinearRule K d) : Submodule K (ℕ → K) where
  carrier := {v | Solves (fun n => R n) v}
  zero_mem' := by
    intro n
    change 0 = R n 0
    rw [map_zero]
  add_mem' := by
    intro v w hv hw n
    change v (n+d) + w (n+d) = R n (window v n + window w n)
    rw [map_add, hv n, hw n]
  smul_mem' := by
    intro c v hv n
    change c • v (n+d) = R n (c • window v n)
    rw [map_smul, hv n]

/-- Evaluation of a solution on its initial block is a linear equivalence. -/
noncomputable def initialEquiv (R : LinearRule K d) : exactSpace R ≃ₗ[K] (Fin d → K) :=
  let E : exactSpace R →ₗ[K] (Fin d → K) := {
    toFun := fun v i => v.val i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  LinearEquiv.ofBijective E ⟨by
    intro v w h
    exact Subtype.ext (eq_of_initial _ v.property w.property (fun i => congrFun h i)), by
    intro a
    exact ⟨⟨extend (fun n => R n) a, extend_solves _ _⟩, funext (extend_initial _ _)⟩⟩

/-- Pass from exact solutions to their germs at infinity. -/
def toGerm (R : LinearRule K d) : exactSpace R →ₗ[K] Germ (atTop : Filter ℕ) K where
  toFun v := (v.val : Germ (atTop : Filter ℕ) K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toGerm_injective (R : LinearRule K d) (hR : Reversible (fun n => R n)) :
    Function.Injective (toGerm R) := by
  intro v w h
  have he := Germ.coe_eq.mp (show (v.val : Germ (atTop : Filter ℕ) K) =
    (w.val : Germ (atTop : Filter ℕ) K) from h)
  exact Subtype.ext (eq_of_sameGerm _ hR v.property w.property (eventually_atTop.1 he))

/-- On a reversible tail the range consists precisely of the germs of
eventual solutions. -/
theorem mem_range_toGerm (R : LinearRule K d) (hR : Reversible (fun n => R n)) (v : ℕ → K) :
    (v : Germ (atTop : Filter ℕ) K) ∈ (toGerm R).range ↔
      EventuallySolves (fun n => R n) v := by
  constructor
  · rintro ⟨u, hu⟩
    have he := Germ.coe_eq.mp (show (u.val : Germ (atTop : Filter ℕ) K) =
      (v : Germ (atTop : Filter ℕ) K) from hu)
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    refine ⟨N, fun n hn => ?_⟩
    have hwindow : window (d := d) u.val n = window v n := by
      funext i
      exact hN (n+i.val) (by omega)
    calc
      v (n+d) = u.val (n+d) := (hN _ (by omega)).symm
      _ = R n (window u.val n) := u.property n
      _ = R n (window v n) := congrArg (R n) hwindow
  · intro hv
    obtain ⟨u, ⟨hu, N, h⟩, _⟩ := germ_representative _ hR hv
    refine ⟨⟨u, hu⟩, ?_⟩
    exact Germ.coe_eq.mpr (eventually_atTop.2 ⟨N, h⟩)

/-- The solution space of germs is isomorphic to a vector space with one
coordinate for each shift before the leading shift. -/
noncomputable def germInitialEquiv (R : LinearRule K d)
    (hR : Reversible (fun n => R n)) :
    (toGerm R).range ≃ₗ[K] (Fin d → K) :=
  (LinearEquiv.ofInjective (toGerm R) (toGerm_injective R hR)).symm.trans (initialEquiv R)

theorem finrank_solutionGerms (R : LinearRule K d) (hR : Reversible (fun n => R n)) :
    Module.finrank K (toGerm R).range = d :=
  (germInitialEquiv R hR).finrank_eq.trans (Module.finrank_fin_fun (R := K))

/-- Independent solutions in the number prescribed by the width span
all solution germs. -/
theorem span_solutionGerms (R : LinearRule K d) (hR : Reversible (fun n => R n))
    (u : Fin d → ℕ → K) (hu : ∀ j, EventuallySolves (fun n => R n) (u j))
    (hi : LinearIndependent K (fun j => (u j : Germ (atTop : Filter ℕ) K))) :
    Submodule.span K (Set.range (fun j => (u j : Germ (atTop : Filter ℕ) K))) =
      (toGerm R).range := by
  let : Module.Finite K (toGerm R).range := Module.Finite.equiv (germInitialEquiv R hR).symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    exact (mem_range_toGerm R hR (u j)).2 (hu j)
  · rw [finrank_span_eq_card hi, finrank_solutionGerms R hR, Fintype.card_fin]


private theorem step_castSucc {m : ℕ} (R : LinearRule K (m+1)) (n : ℕ)
    (a : Fin (m+1) → K) (i : Fin m) :
    step (fun n => R n) n a i.castSucc = a i.succ := by
  unfold step
  rw [dif_pos (show i.val+1 < m+1 by omega)]
  rfl

private theorem step_last {m : ℕ} (R : LinearRule K (m+1)) (n : ℕ)
    (a : Fin (m+1) → K) :
    step (fun n => R n) n a (Fin.last m) = R n a := by
  simp [step]

/-- For a linear recurrence, nonvanishing of the coefficient of the oldest
value permits the block transition to be inverted over the field. -/
theorem reversible_of_trailing_ne_zero {m : ℕ} (R : LinearRule K (m+1))
    (hR : ∀ n, R n (Fin.cons 1 (0 : Fin m → K)) ≠ 0) :
    Reversible (fun n => R n) := by
  intro n b
  let e : Fin (m+1) → K := Fin.cons 1 0
  let tail : Fin m → K := fun i => b i.castSucc
  have split (z : K) : R n (Fin.cons z tail) = z * R n e + R n (Fin.cons 0 tail) := by
    have he : Fin.cons z tail = z • e + Fin.cons (0:K) tail := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, smul_eq_mul]
    rw [he, map_add, map_smul, smul_eq_mul]
  let z := (b (Fin.last m) - R n (Fin.cons 0 tail)) / R n e
  have hz : z * R n e + R n (Fin.cons 0 tail) = b (Fin.last m) := by
    rw [show z = _ from rfl, div_mul_cancel₀ _ (hR n), sub_add_cancel]
  refine ⟨Fin.cons z tail, ?_, ?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [step_last, split, hz]
    · rw [step_castSucc, Fin.cons_succ]
  · intro c hc
    have ht : Fin.tail c = tail := by
      funext j
      have he := congrFun hc j.castSucc
      rw [step_castSucc] at he
      exact he
    have hc' : Fin.cons (c 0) tail = c := by rw [← ht, Fin.cons_self_tail]
    have he := congrFun hc (Fin.last m)
    rw [step_last, ← hc', split, ← hz] at he
    have hz' := mul_right_cancel₀ (hR n) (add_right_cancel he)
    exact hc'.symm.trans (congrArg (fun x => Fin.cons x tail) hz')

end BinomialPowerSums.Recurrence
