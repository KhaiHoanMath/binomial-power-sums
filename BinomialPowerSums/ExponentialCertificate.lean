import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-! # Exact certificates for exponential polynomials

A sparse list represents a finite sum `∑ c * b^r`, with integral coefficients
and natural-number bases. Its executable operations are proved correct in
the kernel. Concrete identities are checked by reduction of finite integer
data, without trusting an external symbolic-algebra program.
-/

namespace BinomialPowerSums.ExponentialCertificate
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Table := List (ℕ × ℤ)

def eval (p : Table) (r : ℕ) : ℚ :=
  (p.map fun t ↦ (t.2 : ℚ) * (t.1 : ℚ)^r).sum

@[simp] theorem eval_nil (r : ℕ) : eval [] r = 0 := rfl

@[simp] theorem eval_cons (b : ℕ) (c : ℤ) (p : Table) (r : ℕ) :
    eval ((b,c)::p) r = (c : ℚ)*(b : ℚ)^r+eval p r := rfl

/-- Merge one fixed leading term against the other sparse table. The
built-in list recursor keeps sorted-table addition linear in their lengths. -/
private def mergeStep (b : ℕ) (c : ℤ) (p : Table) (next : Table → Table)
    (q : Table) : Table :=
  List.rec ((b,c)::p) (fun t q rest ↦
    if b < t.1 then (b,c)::next (t::q)
    else if b=t.1 then (b,c+t.2)::next q
    else t::rest) q

private theorem mergeStep_cons (b : ℕ) (c : ℤ) (p : Table) (next : Table → Table)
    (a : ℕ) (d : ℤ) (q : Table) :
    mergeStep b c p next ((a,d)::q) =
      if b < a then (b,c)::next ((a,d)::q)
      else if b=a then (b,c+d)::next q
      else (a,d)::mergeStep b c p next q := rfl

private theorem eval_mergeStep (b : ℕ) (c : ℤ) (p : Table) (next : Table → Table)
    (r : ℕ) (h : ∀ q,eval (next q) r=eval p r+eval q r) (q : Table) :
    eval (mergeStep b c p next q) r = (c:ℚ)*(b:ℚ)^r+eval p r+eval q r := by
  induction q with
  | nil => simp [mergeStep]
  | cons a q ih =>
    rcases a with ⟨a,d⟩
    rw [mergeStep_cons]
    split_ifs with hlt heq
    · rw [eval_cons,h]
      ring
    · subst a
      rw [eval_cons,h,eval_cons]
      simp only [Int.cast_add]
      ring
    · rw [eval_cons,ih,eval_cons]
      ring

def add (p q : Table) : Table :=
  List.rec (fun q ↦ q)
    (fun t p next q ↦ mergeStep t.1 t.2 p next q) p q

@[simp] theorem add_nil (q : Table) : add [] q=q := rfl

@[simp] theorem add_cons (b : ℕ) (c : ℤ) (p q : Table) :
    add ((b,c)::p) q=mergeStep b c p (add p) q := rfl

theorem eval_add (p q : Table) (r : ℕ) :
    eval (add p q) r = eval p r+eval q r := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    rcases a with ⟨b,c⟩
    rw [add_cons,eval_mergeStep b c p (add p) r ih,eval_cons]

def scale (c : ℤ) (p : Table) : Table := p.map fun t ↦ (t.1,c*t.2)

theorem eval_scale (c : ℤ) (p : Table) (r : ℕ) :
    eval (scale c p) r = (c : ℚ)*eval p r := by
  induction p with
  | nil => simp [scale]
  | cons a p ih =>
    rcases a with ⟨b,d⟩
    simp only [scale,List.map_cons,eval_cons,Int.cast_mul] at *
    rw [ih]
    ring

def termMul (b : ℕ) (c : ℤ) (p : Table) : Table :=
  p.map fun t ↦ (b*t.1,c*t.2)

theorem eval_termMul (b : ℕ) (c : ℤ) (p : Table) (r : ℕ) :
    eval (termMul b c p) r = ((c : ℚ)*(b : ℚ)^r)*eval p r := by
  induction p with
  | nil => simp [termMul]
  | cons a p ih =>
    rcases a with ⟨a,d⟩
    simp only [termMul,List.map_cons,eval_cons,Int.cast_mul,Nat.cast_mul,mul_pow] at *
    rw [ih]
    ring

def mul (p q : Table) : Table :=
  p.foldr (fun t rest ↦ add (termMul t.1 t.2 q) rest) []

@[simp] theorem mul_nil (q : Table) : mul [] q=[] := rfl

@[simp] theorem mul_cons (b : ℕ) (c : ℤ) (p q : Table) :
    mul ((b,c)::p) q=add (termMul b c q) (mul p q) := rfl

theorem eval_mul (p q : Table) (r : ℕ) :
    eval (mul p q) r = eval p r*eval q r := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    rcases a with ⟨b,c⟩
    rw [mul_cons,eval_add,eval_termMul,ih,eval_cons]
    ring

def shift (k : ℕ) (p : Table) : Table :=
  p.map fun t ↦ (t.1,t.2*(t.1 : ℤ)^k)

theorem eval_shift (k : ℕ) (p : Table) (r : ℕ) :
    eval (shift k p) r = eval p (r+k) := by
  induction p with
  | nil => simp [shift]
  | cons a p ih =>
    rcases a with ⟨b,c⟩
    simp only [shift,List.map_cons,eval_cons,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast,pow_add] at *
    rw [ih]
    ring

/-- The first difference in the exponent. -/
def difference (p : Table) : Table := p.map fun t ↦ (t.1,t.2*((t.1 : ℤ)-1))

theorem eval_difference (p : Table) (r : ℕ) :
    eval (difference p) r = eval p (r+1)-eval p r := by
  induction p with
  | nil => simp [difference]
  | cons a p ih =>
    rcases a with ⟨b,c⟩
    simp only [difference,List.map_cons,eval_cons,Int.cast_mul,Int.cast_sub,
      Int.cast_natCast,Int.cast_one,pow_succ] at *
    rw [ih]
    ring

def sum (ps : List Table) : Table := ps.foldr add []

theorem eval_sum (ps : List Table) (r : ℕ) :
    eval (sum ps) r = (ps.map fun p ↦ eval p r).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change eval (add p (sum ps)) r = _
    rw [eval_add,ih,List.map_cons,List.sum_cons]

/-- Remove zero terms after a calculation. -/
def clean (p : Table) : Table := p.filter fun t ↦ t.2≠0

@[simp] theorem clean_nil : clean []=[] := rfl

@[simp] theorem clean_cons (b : ℕ) (c : ℤ) (p : Table) :
    clean ((b,c)::p)=(if c=0 then clean p else (b,c)::clean p) := by
  by_cases hc : c=0 <;> simp [clean,hc]

@[simp] theorem eval_clean (p : Table) (r : ℕ) : eval (clean p) r = eval p r := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨b,c⟩
    by_cases hc : c=0
    · subst c
      simp [clean_cons,ih]
    · simp [clean_cons,hc,ih]

@[simp] theorem eval_reverse (p : Table) (r : ℕ) : eval p.reverse r = eval p r := by
  simp [eval,List.map_reverse,List.sum_reverse]

/-- Laplace expansion calculated in the sparse representation. -/
def determinant {n : ℕ} (A : Fin n → Fin n → Table) : Table :=
  Nat.rec (motive:=fun n ↦ (Fin n → Fin n → Table) → Table)
    (fun _ ↦ [(1,1)])
    (fun n previous A ↦ sum (List.ofFn fun j : Fin (n+1) ↦
      scale ((-1)^j.val) (mul (A 0 j)
        (previous (fun i k ↦ A i.succ (j.succAbove k)))))) n A

@[simp] theorem determinant_zero (A : Fin 0 → Fin 0 → Table) :
    determinant A=[(1,1)] := rfl

@[simp] theorem determinant_succ {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Table) :
    determinant A=sum (List.ofFn fun j : Fin (n+1) ↦
      scale ((-1)^j.val) (mul (A 0 j)
        (determinant (fun i k ↦ A i.succ (j.succAbove k))))) := rfl

theorem eval_determinant {n : ℕ} (A : Fin n → Fin n → Table) (r : ℕ) :
    eval (determinant A) r = Matrix.det (fun i j ↦ eval (A i j) r) := by
  induction n with
  | zero => simp [Matrix.det_fin_zero,eval_cons]
  | succ n ih =>
    rw [determinant_succ,eval_sum,List.map_ofFn,List.sum_ofFn,Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply]
    rw [eval_scale,eval_mul,ih]
    simp only [Int.cast_pow,Int.cast_neg,Int.cast_one]
    change (-1:ℚ)^j.val * (eval (A 0 j) r * Matrix.det (fun i k ↦ eval (A i.succ (j.succAbove k)) r)) =
      (-1:ℚ)^j.val * eval (A 0 j) r * Matrix.det (fun i k ↦ eval (A i.succ (j.succAbove k)) r)
    ring

/-- The negative contribution at one exponent. -/
def negativeAt (p : Table) (k : ℕ) : ℤ :=
  (p.map fun t ↦ min t.2 0 * (t.1 : ℤ)^k).sum

theorem negative_bound (p : Table) (k n B : ℕ)
    (hp : ∀ t ∈ p,t.1 ≤ B) :
    (negativeAt p k : ℚ)*(B : ℚ)^n ≤ eval p (n+k) := by
  induction p with
  | nil => simp [negativeAt]
  | cons t p ih =>
    rcases t with ⟨b,c⟩
    have hb : b ≤ B := hp (b,c) (by simp)
    have hrest : ∀ t ∈ p,t.1 ≤ B := fun t ht ↦ hp t (by simp [ht])
    have hpow : (b : ℚ)^n ≤ (B : ℚ)^n :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) n
    have hc : ((min c 0 : ℤ) : ℚ)*(b : ℚ)^k*(B : ℚ)^n ≤ (c : ℚ)*(b : ℚ)^(n+k) := by
      by_cases hc0 : c ≤ 0
      · rw [min_eq_left hc0]
        have hcQ : (c : ℚ) ≤ 0 := by exact_mod_cast hc0
        have h := mul_le_mul_of_nonpos_left hpow
          (mul_nonpos_of_nonpos_of_nonneg hcQ (by positivity : (0:ℚ) ≤ (b:ℚ)^k))
        calc
          _ ≤ (c:ℚ)*(b:ℚ)^k*(b:ℚ)^n := h
          _ = _ := by rw [pow_add]; ring
      · have hc0' : 0 ≤ c := le_of_lt (lt_of_not_ge hc0)
        rw [min_eq_right hc0']
        norm_num
        exact mul_nonneg (by exact_mod_cast hc0') (by positivity)
    have hrest' := ih hrest
    simp only [negativeAt,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      Int.cast_pow,Int.cast_natCast,eval_cons,pow_add] at *
    linarith

/-- A leading term dominating at one exponent dominates at every larger
exponent as long as no other base exceeds the leading base. -/
theorem positive_of_dominance (p : Table) (B : ℕ) (c : ℤ) (k : ℕ)
    (hB : 0 < B) (hp : ∀ t ∈ p,t.1 ≤ B)
    (h : 0 < c*(B : ℤ)^k+negativeAt p k) :
    ∀ n : ℕ,0 < eval ((B,c)::p) (n+k) := by
  intro n
  have hQ : (0:ℚ) < (c : ℚ)*(B : ℚ)^k+(negativeAt p k : ℚ) := by exact_mod_cast h
  have hpQ : (0:ℚ) < (B : ℚ)^n := pow_pos (by exact_mod_cast hB) n
  have hmul := mul_pos hQ hpQ
  have hbound := negative_bound p k n B hp
  rw [eval_cons,pow_add]
  nlinarith

end
end BinomialPowerSums.ExponentialCertificate
