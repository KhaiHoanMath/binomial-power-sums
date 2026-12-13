import BinomialPowerSums.FifthIndicial

/-! # The finite Fuchs obstruction for the fifth-power operator

Each chosen submultiset is represented by a subset of the four indexed
exponents; equal exponent values retain distinct indices. The exact lower
bounds give positive total Wronskian degree for every putative proper
right-factor order one, two, or three. This file checks that finite
obstruction. It does not assume or prove the general theorem connecting
a differential right factor with Fuchs' relation.
-/
namespace BinomialPowerSums.FifthLocal.FuchsObstruction
open Finset

def conifoldExponents : Fin 4 → ℤ := ![0,1,1,2]
def doubleZeroExponents : Fin 4 → ℤ := ![0,1,3,4]

/-- The order represented by `k : Fin 3` is `k+1`. -/
def correction (k : Fin 3) : ℤ := (k.val*(k.val+1)/2 : ℕ)
def conifoldMinimum : Fin 3 → ℤ := ![0,1,2]
def doubleZeroMinimum : Fin 3 → ℤ := ![0,1,4]
def obstruction : Fin 3 → ℤ := ![1,2,1]

/-- All three finite selection problems, checked by kernel reduction. -/
theorem conifold_bound : ∀ (k : Fin 3) (S : Finset (Fin 4)),
    S.card = k.val+1 → conifoldMinimum k ≤ ∑ i ∈ S, conifoldExponents i := by
  decide

theorem doubleZero_bound : ∀ (k : Fin 3) (S : Finset (Fin 4)),
    S.card = k.val+1 → doubleZeroMinimum k ≤ ∑ i ∈ S, doubleZeroExponents i := by
  decide

theorem obstruction_identity (k : Fin 3) :
    3*conifoldMinimum k+doubleZeroMinimum k+(k.val+1 : ℕ)-4*correction k =
      obstruction k := by
  fin_cases k <;> norm_num [conifoldMinimum,doubleZeroMinimum,correction,obstruction]

theorem obstruction_positive (k : Fin 3) : 0 < obstruction k := by
  fin_cases k <;> norm_num [obstruction]

/-- The selected exponent sum on the six singular points, with the
Wronskian correction: finite points subtract `k(k-1)/2`, while infinity
adds it. Zero contributes no exponents; infinity contributes the order. -/
def wronskianDegreeLower (k : Fin 3) (A B C D : Finset (Fin 4)) : ℤ :=
  (∑ i ∈ A, conifoldExponents i) + (∑ i ∈ B, conifoldExponents i) +
  (∑ i ∈ C, conifoldExponents i) + (∑ i ∈ D, doubleZeroExponents i) +
  (k.val+1 : ℕ) - 4*correction k

/-- Every possible choice of local exponent submultisets has strictly
positive total Wronskian degree. The uniform lower bounds are `1,2,1`. -/
theorem all_choices (k : Fin 3) (A B C D : Finset (Fin 4))
    (hA : A.card = k.val+1) (hB : B.card = k.val+1)
    (hC : C.card = k.val+1) (hD : D.card = k.val+1) :
    obstruction k ≤ wronskianDegreeLower k A B C D := by
  have ha := conifold_bound k A hA
  have hb := conifold_bound k B hB
  have hc := conifold_bound k C hC
  have hd := doubleZero_bound k D hD
  have he := obstruction_identity k
  dsimp [wronskianDegreeLower]
  omega

/-- Additional apparent singularities have nonnegative contributions,
so none can eliminate the positive-degree obstruction. -/
theorem no_fuchs_balance (k : Fin 3) (A B C D : Finset (Fin 4))
    (hA : A.card = k.val+1) (hB : B.card = k.val+1)
    (hC : C.card = k.val+1) (hD : D.card = k.val+1)
    (extra : ℤ) (hextra : 0 ≤ extra) :
    wronskianDegreeLower k A B C D + extra ≠ 0 := by
  have h := all_choices k A B C D hA hB hC hD
  have hp := obstruction_positive k
  omega

end BinomialPowerSums.FifthLocal.FuchsObstruction
