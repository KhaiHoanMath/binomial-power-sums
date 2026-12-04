import BinomialPowerSums.ArithmeticTransfer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite

/-! # Dimension bound for simultaneous backward recurrences -/

namespace BinomialPowerSums.CommonBasis

open Polynomial Filter Finset
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

/-- A fixed vector of polynomial coefficients acting on downward shifts. -/
def SolvesBackward (P : Fin (m+1) → Polynomial K) (v : ℕ → K) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:K) * v (n-i.val) = 0

omit [CharZero K] in
private theorem propagate (P : Fin (m+1) → Polynomial K) (b : Fin (m+1))
    (hb : ∀ i, i < b → P i = 0) (v : ℕ → K) (N : ℕ)
    (hn : ∀ n ≥ N, (P b).eval (n:K) ≠ 0)
    (hrec : ∀ n ≥ N, ∑ i, (P i).eval (n:K) * v (n-i.val) = 0)
    (hstart : ∀ i : Fin m, v (N+i.val) = 0) : ∀ n ≥ N, v n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hN
    by_cases hsmall : n < N+m
    · have h := hstart ⟨n-N, by omega⟩
      simpa only [show N+(n-N)=n by omega] using h
    · have h := hrec (n+b.val) (by omega)
      rw [Finset.sum_eq_single b] at h
      · rw [Nat.add_sub_cancel] at h
        exact (mul_eq_zero.mp h).resolve_left (hn _ (by omega))
      · intro i _ hi
        by_cases hlt : i < b
        · rw [hb i hlt, eval_zero, zero_mul]
        · have hgt : b.val < i.val := (show b < i from lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hi))
          have hi' : i.val ≤ m := by have := i.isLt; omega
          rw [ih (n+b.val-i.val) (by omega) (by omega), mul_zero]
      · simp

/-- The number of linearly independent solution germs is bounded by the
padded width whenever at least one coefficient polynomial is nonzero. -/
theorem card_le_of_common_backward {q : ℕ} (P : Fin (m+1) → Polynomial K)
    (hP : ∃ i, P i ≠ 0) (u : Fin q → ℕ → K)
    (hu : ∀ i, SolvesBackward P (u i))
    (hi : LinearIndependent K (fun i => (u i : Germ (atTop : Filter ℕ) K))) : q ≤ m := by
  classical
  let T := Finset.univ.filter (fun i => P i ≠ 0)
  obtain ⟨a,ha⟩ := hP
  have hT : T.Nonempty := ⟨a, by simpa [T] using ha⟩
  let b := T.min' hT
  have hb : P b ≠ 0 := (Finset.mem_filter.mp (T.min'_mem hT)).2
  have hmin (i) (hlt : i < b) : P i = 0 := by
    by_contra h
    exact hlt.not_ge (T.min'_le i (by simpa [T] using h))
  have hreg : ∀ᶠ n : ℕ in atTop, (P b).eval (n:K) ≠ 0 :=
    atTop_le_cofinite ((Polynomial.finite_setOfPred_isRoot hb).preimage Nat.cast_injective.injOn).compl_mem_cofinite
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hreg.and (Filter.eventually_all.2 hu))
  let A (j : Fin q) (i : Fin m) := u j (N+i.val)
  have hA : LinearIndependent K A := by
    apply Fintype.linearIndependent_iff.2
    intro c hc
    let z (n : ℕ) := ∑ i, c i * u i n
    have hrec (n : ℕ) (hn : N ≤ n) : ∑ i, (P i).eval (n:K) * z (n-i.val) = 0 := by
      simp only [z, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      calc
        ∑ i, (P i).eval (n:K) * (c j * u j (n-i.val)) =
            c j * ∑ i, (P i).eval (n:K) * u j (n-i.val) := by
              simp only [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = 0 := by rw [(hN n hn).2 j, mul_zero]
    have hstart (i : Fin m) : z (N+i.val) = 0 := by
      simpa [z, A, Finset.sum_apply, smul_eq_mul] using congrFun hc i
    have hz := propagate P b hmin z N (fun n hn => (hN n hn).1) hrec hstart
    exact Fintype.linearIndependent_iff.1 hi c
      ((ArithmeticTransfer.germ_sum_eq_zero_iff u c).2 (eventually_atTop.2 ⟨N,hz⟩))
  simpa using hA.fintype_card_le_finrank

/-- Independent width-many solution germs of a common backward recurrence
span every solution germ, regardless of missing endpoint coefficients. -/
theorem span_of_common_backward (P : Fin (m+1) → Polynomial K) (hP : ∃ i, P i ≠ 0)
    (u : Fin m → ℕ → K) (hu : ∀ i, SolvesBackward P (u i))
    (hi : LinearIndependent K (fun i => (u i : Germ (atTop : Filter ℕ) K)))
    (v : ℕ → K) (hv : SolvesBackward P v) :
    (v : Germ (atTop : Filter ℕ) K) ∈ Submodule.span K
      (Set.range (fun i => (u i : Germ (atTop : Filter ℕ) K))) := by
  by_contra hnot
  let z : Fin (m+1) → (ℕ → K) := Fin.snoc u v
  have hz (i : Fin (m+1)) : SolvesBackward P (z i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [z] using hv
    · simpa [z] using hu j
  have he : (fun i => (z i : Germ (atTop : Filter ℕ) K)) =
      Fin.snoc (fun i => (u i : Germ (atTop : Filter ℕ) K)) (v : Germ (atTop : Filter ℕ) K) := by
    funext i
    exact Fin.lastCases (by simp [z]) (fun j => by simp [z]) i
  have h' : LinearIndependent K (fun i => (z i : Germ (atTop : Filter ℕ) K)) :=
    he ▸ linearIndependent_finSnoc.mpr ⟨hi,hnot⟩
  have := card_le_of_common_backward P hP z hz h'
  omega

/-- When the number of independent companion germs equals the padded width,
both endpoints of a nonzero common relation are genuine. -/
theorem common_endpoints (P : Fin (m+1) → Polynomial K) (hP : ∃ i, P i ≠ 0)
    (u : Fin m → ℕ → K) (hu : ∀ i, SolvesBackward P (u i))
    (hi : LinearIndependent K (fun i => (u i : Germ (atTop : Filter ℕ) K))) :
    P 0 ≠ 0 ∧ P (Fin.last m) ≠ 0 := by
  classical
  cases m with
  | zero =>
    obtain ⟨a,ha⟩ := hP
    have he : a = 0 := Fin.ext (by have := a.isLt; change a.val = 0; omega)
    simpa [he] using And.intro ha ha
  | succ m =>
    constructor
    · intro hz
      let Q (i : Fin (m+1)) := (P i.succ).comp (X+1)
      have hQ : ∃ i, Q i ≠ 0 := by
        obtain ⟨a,ha⟩ := hP
        refine Fin.cases (motive := fun a => P a ≠ 0 → ∃ i, Q i ≠ 0)
          (fun h => False.elim (h hz)) (fun i h => ⟨i, ?_⟩) a ha
        intro he
        have hc := congrArg (fun p : Polynomial K => p.comp (X-1)) he
        exact h (by simpa [Q, Polynomial.comp_assoc] using hc)
      have hq (j) : SolvesBackward Q (u j) := by
        obtain ⟨N,hN⟩ := eventually_atTop.1 (hu j)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hh := hN (n+1) (by omega)
        rw [Fin.sum_univ_succ] at hh
        simpa [Q, hz, eval_comp, Nat.cast_succ] using hh
      exact (Nat.not_succ_le_self m) (card_le_of_common_backward Q hQ u hq hi)
    · intro hz
      let Q (i : Fin (m+1)) := P i.castSucc
      have hQ : ∃ i, Q i ≠ 0 := by
        obtain ⟨a,ha⟩ := hP
        exact Fin.lastCases (motive := fun a => P a ≠ 0 → ∃ i, Q i ≠ 0)
          (fun h => False.elim (h hz)) (fun i h => ⟨i,h⟩) a ha
      have hq (j) : SolvesBackward Q (u j) := by
        filter_upwards [hu j] with n hn
        rw [Fin.sum_univ_castSucc] at hn
        simpa only [hz, eval_zero, zero_mul, add_zero, Q, Fin.val_castSucc] using hn
      exact (Nat.not_succ_le_self m) (card_le_of_common_backward Q hQ u hq hi)

end BinomialPowerSums.CommonBasis
