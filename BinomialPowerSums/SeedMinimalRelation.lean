import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# A minimal polynomial relation among integral power series

First minimize the last index of a relation. Any two relations of this
width have zero cross products since the last term can be eliminated.
Within that width minimize the degree of the last polynomial. A common
factor of `X` would contradict this second minimality.
-/

namespace BinomialPowerSums.LucasRelations

open Finset Polynomial
open scoped PowerSeries

private def HasRelation (F : ℕ → ℤ⟦X⟧) (d : ℕ) : Prop :=
  ∃ P : Fin (d+1) → ℤ[X], (∃ i, P i ≠ 0) ∧ ∑ i, (P i : ℤ⟦X⟧) * F i.val = 0

variable {F : ℕ → ℤ⟦X⟧} {d : ℕ}

/-- A relation of minimal width vanishing in the last slot vanishes
identically. This includes the width-zero case. -/
private theorem drop_last (hmin : ∀ e < d, ¬ HasRelation F e)
    (Q : Fin (d+1) → ℤ[X]) (hq : ∑ i, (Q i : ℤ⟦X⟧) * F i.val = 0)
    (hl : Q (Fin.last d) = 0) : ∀ i, Q i = 0 := by
  cases d with
  | zero =>
    intro i
    rwa [show i = Fin.last 0 from Fin.ext (by omega)]
  | succ d =>
    rw [Fin.sum_univ_castSucc, hl, Polynomial.coe_zero, zero_mul, add_zero] at hq
    intro i
    refine Fin.lastCases hl (fun j ↦ ?_) i
    by_contra hj
    exact hmin d (Nat.lt_succ_self _) ⟨fun k ↦ Q k.castSucc, ⟨j,hj⟩, hq⟩

/-- Choose a relation with a nonzero coefficient at the origin, without
altering the last index. -/
private theorem normalized_relation (P : Fin (d+1) → ℤ[X])
    (hp : ∑ i, (P i : ℤ⟦X⟧) * F i.val = 0) (hl : P (Fin.last d) ≠ 0) :
    ∃ Q : Fin (d+1) → ℤ[X], (∑ i, (Q i : ℤ⟦X⟧) * F i.val = 0) ∧
      Q (Fin.last d) ≠ 0 ∧ ∃ i, (Q i).coeff 0 ≠ 0 := by
  classical
  have he : ∃ k : ℕ, ∃ Q : Fin (d+1) → ℤ[X],
      (∑ i, (Q i : ℤ⟦X⟧) * F i.val = 0) ∧ Q (Fin.last d) ≠ 0 ∧
      (Q (Fin.last d)).natDegree = k :=
    ⟨_,P,hp,hl,rfl⟩
  obtain ⟨Q,hq,hne,hdeg⟩ := Nat.find_spec he
  refine ⟨Q,hq,hne,?_⟩
  by_contra hall
  have hdiv (i : Fin (d+1)) : X ∣ Q i :=
    X_dvd_iff.mpr (by by_contra hi; exact hall ⟨i,hi⟩)
  choose R hR using hdiv
  have hr : ∑ i, (R i : ℤ⟦X⟧) * F i.val = 0 := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ))
    rw [mul_zero, mul_sum]
    refine Eq.trans (sum_congr rfl ?_) hq
    intro i _
    rw [hR, Polynomial.coe_mul, Polynomial.coe_X, mul_assoc]
  have hrne : R (Fin.last d) ≠ 0 := by
    intro hzero
    exact hne (by rw [hR, hzero, mul_zero])
  rw [hR, natDegree_mul X_ne_zero hrne, natDegree_X] at hdeg
  exact Nat.find_min he (show (R (Fin.last d)).natDegree < Nat.find he by omega)
    ⟨R,hr,hrne,rfl⟩

private theorem cross_products (hmin : ∀ e < d, ¬ HasRelation F e)
    (P Q : Fin (d+1) → ℤ[X]) (hp : ∑ i, (P i : ℤ⟦X⟧) * F i.val = 0)
    (hl : P (Fin.last d) ≠ 0) (hq : ∑ i, (Q i : ℤ⟦X⟧) * F i.val = 0) :
    ∀ i j, P i * Q j = P j * Q i := by
  let l := Fin.last d
  let R (i : Fin (d+1)) := P l * Q i - Q l * P i
  have hr : ∑ i, (R i : ℤ⟦X⟧) * F i.val = 0 := by
    simp only [R, Polynomial.coe_sub, Polynomial.coe_mul, sub_mul, mul_assoc,
      sum_sub_distrib, ← mul_sum, hq, hp, mul_zero, sub_zero]
  have hrl : R l = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have hcross (i : Fin (d+1)) : P l * Q i = Q l * P i :=
    sub_eq_zero.mp (drop_last hmin R hr hrl i)
  intro i j
  apply mul_left_cancel₀ hl
  change P l * (P i * Q j) = P l * (P j * Q i)
  rw [mul_left_comm (P l) (P i), mul_left_comm (P l) (P j), hcross, hcross]
  ring

/-- A polynomial relation among nonzero series can be taken primitive at
the origin with at least two nonzero components. At that width all other
relations are proportional in the sense of vanishing two-by-two minors. -/
theorem minimal_relation {D : ℕ} (F : ℕ → ℤ⟦X⟧) (hF : ∀ i, F i ≠ 0)
    (h : ∃ d ≤ D, ∃ P : Fin (d+1) → Polynomial ℤ, (∃ i, P i ≠ 0) ∧
      ∑ i, (P i : ℤ⟦X⟧) * F i.val = 0) :
    ∃ d ≤ D, ∃ P : Fin (d+1) → Polynomial ℤ,
      (∑ i, (P i : ℤ⟦X⟧) * F i.val = 0) ∧ (∃ i, (P i).coeff 0 ≠ 0) ∧
      (∃ i j, i ≠ j ∧ P i ≠ 0 ∧ P j ≠ 0) ∧
      ∀ Q : Fin (d+1) → Polynomial ℤ, (∑ i, (Q i : ℤ⟦X⟧) * F i.val = 0) →
        ∀ i j, P i * Q j = P j * Q i := by
  classical
  have hex : ∃ d, HasRelation F d := ⟨h.choose, h.choose_spec.2⟩
  let d := Nat.find hex
  have hmin (e : ℕ) (he : e < d) : ¬ HasRelation F e := Nat.find_min hex he
  obtain ⟨P,⟨k,hk⟩,hp⟩ := (Nat.find_spec hex : HasRelation F d)
  have hl : P (Fin.last d) ≠ 0 := fun hz ↦ hk (drop_last hmin P hp hz k)
  obtain ⟨Q,hq,hlq,h0⟩ := normalized_relation P hp hl
  refine ⟨d,(Nat.find_min' hex h.choose_spec.2).trans h.choose_spec.1,Q,hq,h0,?_,fun R ↦ cross_products hmin Q R hq hlq⟩
  by_contra hn
  rw [sum_eq_single (Fin.last d)] at hq
  · exact mul_ne_zero (Polynomial.coe_eq_zero_iff.not.mpr hlq) (hF _) hq
  · intro i _ hi
    have hz : Q i = 0 := by
      by_contra hne
      exact hn ⟨i,Fin.last d,hi,hne,hlq⟩
    rw [hz, Polynomial.coe_zero, zero_mul]
  · simp

end BinomialPowerSums.LucasRelations
