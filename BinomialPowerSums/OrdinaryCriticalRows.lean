import BinomialPowerSums.OrdinaryCriticalCheck
import BinomialPowerSums.SignedCriticalRows

/-!
# Falling-factorial rows in the syntax of the integer identity check
-/

namespace BinomialPowerSums

namespace KroneckerCheck.Term

variable {R : Type} [CommRing R] (m k : R)

@[simp] theorem eval_add (a b : Term) : (a+b).eval m k = a.eval m k + b.eval m k := rfl

@[simp] theorem eval_mul (a b : Term) : (a*b).eval m k = a.eval m k * b.eval m k := rfl

@[simp] theorem eval_pow (a : Term) (n : ℕ) : (a^n).eval m k = a.eval m k ^ n := rfl

@[simp] theorem eval_sub (a b : Term) : (a-b).eval m k = a.eval m k - b.eval m k := by
  change a.eval m k + ((-1 : ℤ) : R) * b.eval m k = _
  simp [sub_eq_add_neg]

@[simp] theorem eval_zero : (0 : Term).eval m k = 0 := by
  change ((0 : ℤ) : R) = 0
  simp

@[simp] theorem eval_one : (1 : Term).eval m k = 1 := by
  change ((1 : ℤ) : R) = 1
  simp

@[simp] theorem eval_u : u.eval m k = m := rfl

@[simp] theorem eval_v : v.eval m k = k := rfl

@[simp] theorem eval_lit (n : ℤ) : (lit n).eval m k = n := rfl

noncomputable def falling : ℕ → Term
  | 0 => 1
  | n+1 => falling n * (u - lit n)

theorem eval_falling (n : ℕ) : (falling n).eval m k = (descPochhammer R n).eval m := by
  induction n with
  | zero => simp [falling]
  | succ n ih => simp [falling, ih, descPochhammer_succ_eval]

end KroneckerCheck.Term

namespace PascalRows

open KroneckerCheck KroneckerCheck.Term

noncomputable def termSum : (n : ℕ) → (Fin n → Term) → Term
  | 0, _ => 0
  | n+1, f => f 0 + termSum n (fun i => f i.succ)

theorem eval_termSum (n : ℕ) (f : Fin n → Term) (m k : ℂ) :
    (termSum n f).eval m k = ∑ j, (f j).eval m k := by
  induction n with
  | zero => simp [termSum]
  | succ n ih => rw [Fin.sum_univ_succ, termSum, eval_add, ih]

noncomputable def termRow {d : ℕ} (c : Fin (d+1) → ℤ) : Term :=
  termSum _ fun j => lit (c j) * falling j.val

theorem eval_rowPoly {d : ℕ} (c : Fin (d+1) → ℤ) (m k : ℂ) :
    (termRow c).eval m k = rowPoly c m := by
  simp only [rowPoly,termRow,eval_termSum,eval_mul,eval_lit,eval_falling]

end PascalRows

end BinomialPowerSums
