import BinomialPowerSums.OrdinaryCriticalEquation

/-!
# Integer certificates for ordinary rows

Each step records two polynomials A and B in the row and column numbers.
The pair from the preceding step determines the extra weight on the current
row. A local identity, checked by Kronecker substitution, propagates the
weighted row to the next one. The two endpoint pairs are zero.
-/

namespace BinomialPowerSums.PascalRows.Ordinary

open KroneckerCheck KroneckerCheck.Term ComplexSeed
open scoped PowerSeries

noncomputable section

variable {r d : ℕ}

def carry (a b : Term) : Term := a.shift (u+1) v + b.shift (u+1) (v+1)

def evaluate (a : Term) (m k : ℂ) := a.eval m k

theorem carry_eq (a b : Term) : evaluate (carry a b) = transfer 1 (evaluate a) (evaluate b) := by
  funext m k
  simp [carry,evaluate,eval_shift,transfer]

theorem eval_int (a : Term) (m k : ℤ) : ((a.eval m k : ℤ) : ℂ) = a.eval (m:ℂ) (k:ℂ) := by
  induction a <;> simp_all [eval]

/-- Both the exceptional row at zero and the polynomial identity at
positive rows are tested in the integers. -/
structure Step (r : ℕ) (p : Term) (c : Fin (d+1) → ℤ) (a b : Term) : Prop where
  origin : (p + termRow c).eval (0 : ℤ) 0 = 0
  identity : (u^r * (p + termRow c) - ((u-v)^r*a + v^r*b)).test = 0

theorem Step.apply {p a b : Term} {c : Fin (d+1) → ℤ}
    (h : Step r p c a b) (hr : 0 < r) {cs : List (Fin (d+1) → ℤ)}
    (tail : ordinaryAcc r (evaluate (carry a b)) + act (ordinarySeries r) cs = 0) :
    ordinaryAcc r (evaluate p) + act (ordinarySeries r) (c::cs) = 0 := by
  rw [carry_eq] at tail
  refine ordinary_step hr (evaluate p) (evaluate a) (evaluate b) c cs ?_ ?_ tail
  · have hz := eval_int (p+termRow c) 0 0
    rw [h.origin,Int.cast_zero,eval_add,eval_rowPoly] at hz
    exact hz.symm
  · intro m k
    have H := of_test h.identity m k
    simp only [eval_sub,eval_mul,eval_pow,eval_add,eval_u,eval_v,eval_rowPoly] at H
    exact sub_eq_zero.mp H

theorem end_steps (r d : ℕ) :
    ordinaryAcc r (evaluate (carry 0 0)) + act (d:=d) (ordinarySeries r) [] = 0 := by
  apply ordinary_empty
  intro m k
  simp [evaluate,carry,eval_shift]

theorem begin_steps {s : List (Fin (d+1) → ℤ)}
    (h : ordinaryAcc r (evaluate (carry 0 0)) + act (ordinarySeries r) s = 0) :
    act (ordinarySeries r) s = 0 := by
  have he : evaluate (carry 0 0) = fun _ _ => 0 := by
    funext m k
    simp [evaluate,carry,eval_shift]
  rw [he] at h
  exact ordinary_initial r _ h

end
end BinomialPowerSums.PascalRows.Ordinary
