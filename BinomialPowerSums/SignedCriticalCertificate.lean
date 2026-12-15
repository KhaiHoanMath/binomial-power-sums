import BinomialPowerSums.SignedCriticalTransfer
import BinomialPowerSums.OrdinaryCriticalRows

/-!
# A finite test for a signed differential equation

A record contains the two pairs of Pascal weights for a shift and the
row polynomial in the unrestricted binomial row number. Each step
verifies the conversion to falling factorials, the boundary at zero,
and the two bivariate identities. The recurrence starts at the constant
coefficient and the carry after the last shift must vanish identically.
-/

namespace BinomialPowerSums.SignedRows

open PascalRows KroneckerCheck KroneckerCheck.Term ComplexSeed
open scoped PowerSeries
noncomputable section

/-- Dense coefficient lists in ascending order. -/
noncomputable def polynomial : List ℤ → Term
  | [] => 0
  | a::as => lit a + u * polynomial as

noncomputable def combine : List (List ℤ) → Term
  | [] => 0
  | a::as => polynomial a + v * combine as

structure Data where
  q : Term
  a : Term
  g : Term

/-- The second Pascal weight follows from reflection in the row midpoint. -/
def Data.b (w : Data) := w.a.shift u (u-v)

def Data.h (w : Data) := 0 - w.g.shift u (u-v)

def shiftRow (a b : Term) : Term := a.shift (u+1) v - b.shift (u+1) (v+1)

def identity (r : ℕ) (p a b : Term) : Term :=
  u^r * p - ((u-v)^r * a + v^r * b)

def interpret (t : Term) (m k : ℂ) := t.eval m k

variable {r d : ℕ}

theorem shiftRow_eval (a b : Term) :
    interpret (shiftRow a b) = transfer (-1) (interpret a) (interpret b) := by
  funext m k
  simp [interpret,shiftRow,eval_shift,transfer,sub_eq_add_neg]

def Holds (r : ℕ) (t : Term) (cs : List (Fin (d+1) → ℤ)) : Prop :=
  signedAcc r (interpret t) + act (alternatingSeries r) cs = 0

theorem step (hr : 0 < r) (t : Term) (c : Fin (d+1) → ℤ) (cs : List (Fin (d+1) → ℤ))
    (w : Data)
    (hc : (termRow c - w.q.shift ((1 + 1)*u) 0).test = 0)
    (h0 : ((t + w.q).shift 0 0).test = 0)
    (he : (identity r (t + w.q.shift u 0) w.a w.b).test = 0)
    (ho : (identity r (0 - shiftRow w.a w.b) w.g w.h).test = 0)
    (ht : Holds r (shiftRow w.g w.h) cs) : Holds r t (c::cs) := by
  apply signed_step hr (interpret t) (interpret w.a) (interpret w.b)
    (interpret w.g) (interpret w.h) c cs (fun m => w.q.eval m (0:ℂ))
  · intro m
    simpa only [eval_sub,eval_rowPoly,eval_shift,eval_mul,eval_add,eval_one,eval_zero,eval_u,
      one_add_one_eq_two,sub_eq_zero] using Term.of_test hc m 0
  · simpa only [interpret,eval_shift,eval_zero,eval_add] using Term.of_test h0 (0:ℂ) 0
  · intro m k
    simpa only [identity,interpret,eval_sub,eval_mul,eval_pow,eval_add,eval_shift,eval_zero,
      eval_u,eval_v,sub_eq_zero] using Term.of_test he m k
  · intro m k
    rw [← shiftRow_eval]
    simpa only [identity,interpret,eval_sub,eval_mul,eval_pow,eval_add,eval_zero,eval_u,eval_v,
      zero_sub,sub_eq_zero] using Term.of_test ho m k
  · rw [← shiftRow_eval]
    exact ht

theorem nil (r d : ℕ) (t : Term) (ht : t.test = 0) : Holds r t (d:=d) [] := by
  unfold Holds
  ext n
  simp [signedAcc,weighted,interpret,Term.of_test ht,act]

theorem initial (r : ℕ) (cs : List (Fin (d+1) → ℤ)) (h : Holds r 0 cs) :
    act (alternatingSeries r) cs = 0 := by
  apply signed_initial r
  have h0 : interpret 0 = fun _ _ => 0 := by funext m k; simp [interpret]
  rw [← h0]
  exact h

end
end BinomialPowerSums.SignedRows
