import BinomialPowerSums.SeedClassicalCritical
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Row-by-row certificates for differential equations of binomial sums

Write a weighted Pascal row as a sum against a polynomial in the row
number and column number. An identity of the form

    mʳ P(m,k) = (m-k)ʳ A(m,k) + kʳ B(m,k)

lowers the row by one. For a signed row the two terms in the resulting
weight occur with opposite signs. Two such reductions at a time account
for the change of variable and the outer sign in the alternating sequence.
This method keeps the polynomial degree bounded as the number of shifts
in a differential equation grows.
-/

namespace BinomialPowerSums.PascalRows

open Finset ComplexSeed
open scoped PowerSeries Polynomial

noncomputable section

/-- Weight a row coefficient by falling factorials, so the operator uses
ordinary derivatives in its output. -/
def rowPoly {d : ℕ} (c : Fin (d+1) → ℤ) (m : ℂ) :=
  ∑ j, (c j : ℂ) * (descPochhammer ℂ j.val).eval m

def diag (u : ℕ → ℂ) {d : ℕ} (c : Fin (d+1) → ℤ) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun i => rowPoly c i * u i)

noncomputable def act (u : ℕ → ℂ) {d : ℕ} : List (Fin (d+1) → ℤ) → ℂ⟦X⟧
  | [] => 0
  | c::cs => diag u c + PowerSeries.X * act u cs

def transfer (ε : ℂ) (a b : ℂ → ℂ → ℂ) (m k : ℂ) :=
  a (m+1) k + ε * b (m+1) (k+1)

def weighted (ε : ℂ) (r n : ℕ) (p : ℂ → ℂ → ℂ) : ℂ :=
  ∑ k ∈ range (n+1), ε^k * (n.choose k : ℂ)^r * p n k

def ordinaryAcc (r : ℕ) (p : ℂ → ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n => weighted 1 r n p)

def signedAcc (r : ℕ) (p : ℂ → ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n => (-1:ℂ)^n * weighted (-1) r (2*n) p)

def oddAcc (r : ℕ) (p : ℂ → ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n => (-1:ℂ)^n * weighted (-1) r (2*n+1) p)

variable {r d : ℕ}

theorem lower (ε : ℂ) (hr : 0 < r) (p a b : ℂ → ℂ → ℂ)
    (h : ∀ m k, m^r*p m k = (m-k)^r*a m k + k^r*b m k) (n : ℕ) :
    weighted ε r (n+1) p = weighted ε r n (transfer ε a b) := by
  apply mul_left_cancel₀ (pow_ne_zero r (by exact_mod_cast Nat.succ_ne_zero n : (↑(n+1 : ℕ):ℂ) ≠ 0))
  unfold weighted
  rw [mul_sum,mul_sum]
  simp_rw [mul_left_comm ((↑(n+1 : ℕ):ℂ)^r) (_ * _) (p _ _),h,mul_add,transfer,mul_add]
  rw [sum_add_distrib,sum_add_distrib]
  congr 1
  · rw [sum_range_succ]
    simp only [sub_self,zero_pow hr.ne',zero_mul,mul_zero,add_zero]
    refine sum_congr rfl fun k hk => ?_
    have he : ((n+1).choose k:ℂ) * (↑(n+1:ℕ)-(k:ℂ)) = (n.choose k:ℂ) * ↑(n+1:ℕ) := by
      rw [← Nat.cast_sub (show k ≤ n+1 from (mem_range.mp hk).le),← Nat.cast_mul,
        ← Nat.choose_mul_succ_eq,Nat.cast_mul]
    rw [← mul_assoc, mul_assoc (ε^k), ← mul_pow, he,mul_pow,Nat.cast_succ]
    ring
  · rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_pow hr.ne',zero_mul,mul_zero,add_zero]
    refine sum_congr rfl fun k _ => ?_
    have he : ((n+1).choose (k+1):ℂ) * ↑(k+1:ℕ) = (n.choose k:ℂ) * ↑(n+1:ℕ) := by
      rw [← Nat.cast_mul, ← Nat.add_one_mul_choose_eq,Nat.cast_mul,mul_comm]
    rw [← mul_assoc, mul_assoc (ε^(k+1)), ← mul_pow,he,mul_pow,Nat.cast_succ,Nat.cast_succ,pow_succ]
    ring

private theorem ordinary_add (r : ℕ) (p : ℂ → ℂ → ℂ) (c : Fin (d+1) → ℤ) :
    ordinaryAcc r p + diag (ordinarySeries r) c =
      ordinaryAcc r (fun m k => p m k + rowPoly c m) := by
  ext n
  simp only [ordinaryAcc,diag,PowerSeries.coeff_mk,map_add,weighted,one_pow,one_mul,ordinarySeries,
    ordinary,Nat.cast_sum,Nat.cast_pow,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl (fun k _ => mul_comm _ _)

theorem ordinary_step (hr : 0 < r) (p a b : ℂ → ℂ → ℂ)
    (c : Fin (d+1) → ℤ) (cs : List (Fin (d+1) → ℤ))
    (h0 : p 0 0 + rowPoly c 0 = 0)
    (h : ∀ m k, m^r*(p m k + rowPoly c m) = (m-k)^r*a m k + k^r*b m k)
    (tail : ordinaryAcc r (transfer 1 a b) + act (ordinarySeries r) cs = 0) :
    ordinaryAcc r p + act (ordinarySeries r) (c::cs) = 0 := by
  rw [act,← add_assoc,ordinary_add]
  have hstep : ordinaryAcc r (fun m k => p m k + rowPoly c m) =
      PowerSeries.X * ordinaryAcc r (transfer 1 a b) := by
    ext n
    cases n with
    | zero => simp [ordinaryAcc,weighted,h0]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [ordinaryAcc,PowerSeries.coeff_mk]
      exact lower 1 hr (fun m k => p m k + rowPoly c m) a b h n
  rw [hstep,← mul_add,tail,mul_zero]

theorem ordinary_step_poly (hr : 0 < r) (p a b : ℂ → ℂ → ℂ)
    (c : Fin (d+1) → ℤ) (cs : List (Fin (d+1) → ℤ))
    (q : ℂ → ℂ) (hq : ∀ m, rowPoly c m = q m)
    (h0 : p 0 0 + q 0 = 0)
    (h : ∀ m k, m^r*(p m k + q m) = (m-k)^r*a m k + k^r*b m k)
    (tail : ordinaryAcc r (transfer 1 a b) + act (ordinarySeries r) cs = 0) :
    ordinaryAcc r p + act (ordinarySeries r) (c::cs) = 0 :=
  ordinary_step hr p a b c cs (by rwa [hq]) (by simp_rw [hq]; exact h) tail

theorem ordinary_empty (r d : ℕ) (p : ℂ → ℂ → ℂ) (hp : ∀ m k, p m k = 0) :
    ordinaryAcc r p + act (ordinarySeries r) (d:=d) [] = 0 := by
  ext n
  simp [ordinaryAcc,weighted,hp,act]

theorem ordinary_initial (r : ℕ) (f : ℂ⟦X⟧)
    (h : ordinaryAcc r (fun _ _ => 0) + f = 0) : f = 0 := by
  have he : ordinaryAcc r (fun _ _ => 0) = 0 := by ext; simp [ordinaryAcc,weighted]
  rwa [he,zero_add] at h

end
end BinomialPowerSums.PascalRows
