import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Checking bivariate identities by Kronecker substitution

For the identities of the moment calculation, expansion by distributivity
can be expensive. We prove a one-point test for equality in any commutative
ring. An expression of degree at most D in its first variable can be
tested at (B, B^(D+1)) as long as B is larger than the sum of absolute
values of the coefficients before collecting terms.

Only the integer tests need computation. They are reduced in the kernel.
-/

namespace BinomialPowerSums.KroneckerCheck

inductive Term
  | lit (z : ℤ)
  | u
  | v
  | add (a b : Term)
  | mul (a b : Term)
  | pow (a : Term) (n : ℕ)

namespace Term

instance : Add Term := ⟨add⟩
instance : Mul Term := ⟨mul⟩
instance : Pow Term ℕ := ⟨pow⟩
instance : Neg Term := ⟨fun a => mul (lit (-1)) a⟩
instance : Sub Term := ⟨fun a b => add a (-b)⟩
instance (n : ℕ) : OfNat Term n := ⟨lit n⟩

noncomputable def eval {R : Type} [CommRing R] (x y : R) : Term → R
  | lit z => z
  | u => x
  | v => y
  | add a b => eval x y a + eval x y b
  | mul a b => eval x y a * eval x y b
  | pow a n => eval x y a ^ n

noncomputable def degree : Term → ℕ
  | lit _ | v => 0
  | u => 1
  | add a b => max a.degree b.degree
  | mul a b => a.degree + b.degree
  | pow a n => a.degree * n

noncomputable def weight : Term → ℕ
  | lit z => z.natAbs
  | u | v => 1
  | add a b => a.weight + b.weight
  | mul a b => a.weight * b.weight
  | pow a n => a.weight ^ n

noncomputable def test (a : Term) : ℤ :=
  let B : ℤ := a.weight + 1
  eval B (B ^ (a.degree + 1)) a

end Term

open Finset

private def Expansion (e : ∀ {R : Type} [CommRing R], R → R → R) (d w : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (c : ι → ℤ),
    (∀ i, a i ≤ d) ∧ (∑ i, (c i).natAbs) ≤ w ∧
    ∀ {R : Type} [CommRing R] (x y : R), e x y = ∑ i, (c i : R) * x ^ a i * y ^ b i

private theorem expand_lit (z : ℤ) :
    Expansion (fun _ _ => z) 0 z.natAbs := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ => z, ?_, ?_, ?_⟩ <;> simp

variable {d w d' w' : ℕ} {e f : ∀ {R : Type} [CommRing R], R → R → R}

private theorem Expansion.add (h : Expansion @e d w) (h' : Expansion @f d' w') :
    Expansion (fun x y => e x y + f x y) (max d d') (w+w') := by
  obtain ⟨ι, _, a, b, c, ha, hw, he⟩ := h
  obtain ⟨κ, _, p, q, z, hp, hv, hf⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a p, Sum.elim b q, Sum.elim c z, ?_, ?_, ?_⟩
  · rintro (i|i)
    · exact (ha i).trans (le_max_left ..)
    · exact (hp i).trans (le_max_right ..)
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add hw hv
  · intro R _ x y
    dsimp only
    rw [Fintype.sum_sum_type, he, hf]
    rfl

private theorem Expansion.mul (h : Expansion @e d w) (h' : Expansion @f d' w') :
    Expansion (fun x y => e x y * f x y) (d+d') (w*w') := by
  obtain ⟨ι, _, a, b, c, ha, hw, he⟩ := h
  obtain ⟨κ, _, p, q, z, hp, hv, hf⟩ := h'
  refine ⟨ι × κ, inferInstance, fun i => a i.1 + p i.2, fun i => b i.1 + q i.2,
    fun i => c i.1 * z i.2, fun i => Nat.add_le_add (ha _) (hp _), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [Int.natAbs_mul, ← mul_sum, ← sum_mul]
    exact Nat.mul_le_mul hw hv
  · intro R _ x y
    dsimp only
    rw [Fintype.sum_prod_type, he, hf, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Int.cast_mul,pow_add,pow_add]
    ring

private theorem Expansion.pow (h : Expansion @e d w) (n : ℕ) :
    Expansion (fun x y => e x y ^ n) (d*n) (w^n) := by
  induction n with
  | zero =>
    simpa only [pow_zero, Nat.mul_zero, Int.cast_one, Int.natAbs_one] using expand_lit 1
  | succ n ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul h

private theorem expand (t : Term) :
    Expansion (fun x y => t.eval x y) t.degree t.weight := by
  induction t with
  | lit z => exact expand_lit z
  | u => refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩ <;>
      simp [Term.eval,Term.degree,Term.weight]
  | v => refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩ <;>
      simp [Term.eval,Term.degree,Term.weight]
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | pow _ n ha => exact ha.pow n

variable {R : Type} [CommRing R]

private theorem digits {ι : Type} [Fintype ι] {B : ℤ} (hB : B ≠ 0) (D : ℕ)
    (a : ι → ℕ) (ha : ∀ i, a i < D) (c : ι → ℤ) (hc : ∑ i, (c i).natAbs < B.natAbs)
    (he : ∑ i, c i * B ^ a i = 0) (g : ℕ → R) :
    ∑ i, (c i : R) * g (a i) = 0 := by
  induction D generalizing a c g with
  | zero =>
    exact sum_eq_zero fun i _ => (Nat.not_lt_zero _ (ha i)).elim
  | succ D ih =>
    let v (i : ι) := if a i = 0 then c i else 0
    let w (i : ι) := if a i = 0 then 0 else c i
    have hv : (∑ i, v i).natAbs < B.natAbs := by
      refine lt_of_le_of_lt ((Int.natAbs_sum_le _ _).trans ?_) hc
      exact sum_le_sum fun i _ => by unfold v; split <;> simp
    have hw : ∑ i, (w i).natAbs < B.natAbs := by
      exact lt_of_le_of_lt (sum_le_sum fun i _ => by unfold w; split <;> simp) hc
    have hd : (∑ i, v i) + B * ∑ i, w i * B ^ (a i - 1) = 0 := by
      rw [mul_sum, ← sum_add_distrib, ← he]
      refine sum_congr rfl fun i _ => ?_
      unfold v w
      cases a i with
      | zero => simp
      | succ n => simp [pow_succ]; ring
    have h₀ : ∑ i, v i = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ hv
      rw [eq_neg_of_add_eq_zero_left hd]
      exact dvd_neg.mpr (dvd_mul_right ..)
    rw [h₀,zero_add] at hd
    by_cases h : D = 0
    · have hzero (i : ι) : a i = 0 := by have := ha i; omega
      have hh : ∑ i, c i = 0 := by simpa only [v,hzero,if_true] using h₀
      simp only [hzero, ← sum_mul, ← Int.cast_sum, hh, Int.cast_zero, zero_mul]
    have ht := ih (fun i => a i - 1) (fun i => by have := ha i; omega) w hw
      ((mul_eq_zero.mp hd).resolve_left hB) (fun j => g (j+1))
    have hv' : (∑ i, (v i : R)) * g 0 = 0 := by rw [← Int.cast_sum,h₀,Int.cast_zero,zero_mul]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hv' ht).trans (zero_add _))
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold v w
    cases a i <;> simp

namespace Term

/-- A single, separation-bounded integer evaluation certifies a polynomial identity. -/
theorem of_test {t : Term} (h : t.test = 0) (x y : R) : t.eval x y = 0 := by
  obtain ⟨ι, _, a, b, c, ha, hw, he⟩ := expand t
  let B : ℤ := t.weight + 1
  let N := t.degree + 1
  let j (i : ι) := a i + N*b i
  have hB : B ≠ 0 := by unfold B; omega
  have hc : ∑ i, (c i).natAbs < B.natAbs := by unfold B; omega
  have hj (i : ι) : j i < univ.sup j + 1 := Nat.lt_succ_of_le (le_sup (mem_univ i))
  have h' : ∑ i, c i * B ^ j i = 0 := by
    change t.eval B (B^N) = 0 at h
    change ∀ {S : Type} [CommRing S] (u v : S), t.eval u v =
      ∑ i, (c i : S) * u ^ a i * v ^ b i at he
    simpa only [j,pow_add,pow_mul,← mul_assoc,Int.cast_id] using
      (he B (B^N)).symm.trans h
  have hz := digits hB _ j hj c hc h' (fun i => x^(i%N) * y^(i/N))
  have l (i : ι) : a i < N := Nat.lt_succ_of_le (ha i)
  have hm (i : ι) : j i % N = a i := by
    unfold j
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (l i)]
  have hd (i : ι) : j i / N = b i := by
    unfold j
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (l i), zero_add]
  refine (he x y).trans ?_
  simpa only [hm, hd, ← mul_assoc] using hz

noncomputable def shiftAux (x y : Term) : Term → Term
  | lit z => lit z
  | u => x
  | v => y
  | add a b => add (shiftAux x y a) (shiftAux x y b)
  | mul a b => mul (shiftAux x y a) (shiftAux x y b)
  | pow a n => pow (shiftAux x y a) n

noncomputable def shift (t x y : Term) := shiftAux x y t

theorem eval_shift (t x y : Term) (m k : R) :
    (t.shift x y).eval m k = t.eval (x.eval m k) (y.eval m k) := by
  unfold shift
  induction t <;> simp_all [shiftAux,eval]

end Term

end BinomialPowerSums.KroneckerCheck
