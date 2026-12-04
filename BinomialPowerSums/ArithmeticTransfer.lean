import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic.Ring

/-!
# Transfer of polynomial-coefficient annihilators

The congruences in the manuscript are expressed using the rational
`p`-adic norm. Two `p`-integral rationals have the same residue exactly
when their difference has norm strictly less than one. The auxiliary
relation `Tracks` allows `p` to vary through all sufficiently large primes.

`transfer` is the manuscript's proposition on transfer of annihilators.
The operator is given by its finite list of monomials `aᵢ n^eᵢ S^sᵢ`.
This representation allows several monomials with the same shift.
-/

namespace BinomialPowerSums.ArithmeticTransfer

open Filter
open scoped BigOperators

/-- For all sufficiently large primes `p`, `x p` reduces to `a` modulo `p`.
A fixed rational `a` is `p`-integral outside finitely many primes. -/
def Tracks (x : ℕ → ℚ) (a : ℚ) : Prop :=
  ∀ᶠ p in atTop, p.Prime → padicNorm p (x p - a) < 1

private theorem eventually_unit {a : ℚ} (ha : a ≠ 0) :
    ∀ᶠ p in atTop, p.Prime → padicNorm p a = 1 := by
  filter_upwards [eventually_ge_atTop (a.num.natAbs + a.den + 1)] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  have ha' : a.num ≠ 0 := by
    intro h
    exact ha (by simpa [h] using (Rat.num_div_den a).symm)
  have ho : 0 < a.num.natAbs :=
    Nat.pos_of_ne_zero (fun h => ha' (Int.natAbs_eq_zero.mp h))
  have hn : ¬ (p : ℤ) ∣ a.num := by
    rw [Int.ofNat_dvd_left]
    intro hc
    have := Nat.le_of_dvd ho hc
    omega
  have hd : ¬ p ∣ a.den := by
    intro hc
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero a.den_ne_zero) hc
    omega
  calc
    padicNorm p a = padicNorm p ((a.num : ℚ) / a.den) := by rw [Rat.num_div_den]
    _ = 1 := by rw [padicNorm.div, (padicNorm.int_eq_one_iff _).2 hn,
                    (padicNorm.nat_eq_one_iff _).2 hd, div_one]

private theorem eventually_integral (a : ℚ) :
    ∀ᶠ p in atTop, p.Prime → padicNorm p a ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · filter_upwards [eventually_unit h] with p hp hp'
    exact (hp hp').le

namespace Tracks

theorem const (a : ℚ) : Tracks (fun _ => a) a := by simp [Tracks]

theorem prime : Tracks (fun p => (p : ℚ)) 0 := by
  apply Filter.Eventually.of_forall
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  simpa only [sub_zero] using (padicNorm.padicNorm_p_lt_one hp.one_lt)

theorem integral {x : ℕ → ℚ} {a : ℚ} (hx : Tracks x a) :
    ∀ᶠ p in atTop, p.Prime → padicNorm p (x p) ≤ 1 := by
  filter_upwards [hx, eventually_integral a] with p hp hq hprime
  let : Fact p.Prime := ⟨hprime⟩
  calc
    padicNorm p (x p) = padicNorm p ((x p - a) + a) := by rw [sub_add_cancel]
    _ ≤ max (padicNorm p (x p - a)) (padicNorm p a) := padicNorm.nonarchimedean
    _ ≤ 1 := max_le (hp hprime).le (hq hprime)

theorem add {x y : ℕ → ℚ} {a b : ℚ} (hx : Tracks x a) (hy : Tracks y b) :
    Tracks (fun p => x p + y p) (a+b) := by
  filter_upwards [hx, hy] with p h₁ h₂ hp
  let : Fact p.Prime := ⟨hp⟩
  change padicNorm p ((x p + y p) - (a+b)) < 1
  rw [show (x p + y p) - (a+b) = (x p-a) + (y p-b) by ring]
  exact lt_of_le_of_lt padicNorm.nonarchimedean (max_lt (h₁ hp) (h₂ hp))

theorem mul {x y : ℕ → ℚ} {a b : ℚ} (hx : Tracks x a) (hy : Tracks y b) :
    Tracks (fun p => x p * y p) (a*b) := by
  filter_upwards [hx, hy, hy.integral, eventually_integral a] with p h₁ h₂ h₃ h₄ hp
  let : Fact p.Prime := ⟨hp⟩
  change padicNorm p (x p*y p - a*b) < 1
  rw [show x p*y p - a*b = (x p-a)*y p + a*(y p-b) by ring]
  apply lt_of_le_of_lt padicNorm.nonarchimedean
  apply max_lt
  · rw [padicNorm.mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (padicNorm.nonneg _) (h₃ hp)) (h₁ hp)
  · rw [padicNorm.mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (padicNorm.nonneg _) (h₄ hp)) (h₂ hp)

theorem pow {x : ℕ → ℚ} {a : ℚ} (hx : Tracks x a) (k : ℕ) :
    Tracks (fun p => (x p)^k) (a^k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hx

theorem sum {ι : Type*} [Fintype ι] {x : ι → ℕ → ℚ} {a : ι → ℚ}
    (hx : ∀ i, Tracks (x i) (a i)) :
    Tracks (fun p => ∑ i, x i p) (∑ i, a i) := by
  have hall := Filter.eventually_all.2 hx
  filter_upwards [hall] with p h hp
  let : Fact p.Prime := ⟨hp⟩
  change padicNorm p ((∑ i, x i p) - ∑ i, a i) < 1
  rw [← Finset.sum_sub_distrib]
  exact padicNorm.sum_lt' (fun i _ => h i hp) zero_lt_one

/-- A rational divisible by all sufficiently large primes vanishes. -/
theorem zero_of_eventually_zero {x : ℕ → ℚ} {a : ℚ} (hx : Tracks x a)
    (hz : ∀ᶠ p in atTop, p.Prime → x p = 0) : a = 0 := by
  by_contra ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx.and hz).and (eventually_unit ha))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes N
  obtain ⟨⟨hu, hv⟩, hw⟩ := hN p hp
  have h := hu hp'
  rw [hv hp', zero_sub, padicNorm.neg, hw hp'] at h
  exact (lt_irrefl _ h)

/-- Extra positive powers of `p` annihilate a residue. -/
theorem higher_weight {x : ℕ → ℚ} {a : ℚ} {w W : ℕ} (hw : w < W)
    (hx : Tracks (fun p => (p : ℚ)^w * x p) a) :
    Tracks (fun p => (p : ℚ)^W * x p) 0 := by
  obtain ⟨k, hk⟩ : ∃ k, W = (k+1) + w := ⟨W-w-1, by omega⟩
  rw [hk]
  simpa only [pow_add, mul_assoc, zero_pow (by omega : k+1 ≠ 0), zero_mul] using
    (prime.pow (k+1)).mul hx

end Tracks

/-- Transfer a finite complex linear relation from rational samples to their
residues. Applying every rational-linear functional on the coefficient space
avoids any choice of a coefficient basis. -/
theorem transfer_linear_relation {ι : Type*} [Fintype ι]
    (a : ι → ℂ) {x : ι → ℕ → ℚ} {y : ι → ℚ}
    (hx : ∀ i, Tracks (x i) (y i))
    (hz : ∀ᶠ p in atTop, p.Prime → ∑ i, x i p • a i = 0) :
    ∑ i, y i • a i = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).1
  intro φ
  have h := Tracks.sum (fun i => (hx i).mul (Tracks.const (φ (a i))))
  have hr : ∀ᶠ p in atTop, p.Prime → ∑ i, x i p * φ (a i) = 0 := by
    filter_upwards [hz] with p hp hp'
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg φ (hp hp')
  simpa only [map_sum, map_smul, smul_eq_mul] using h.zero_of_eventually_zero hr

/-- The action of a polynomial-coefficient shift operator written as a finite
sum of monomials `a i * n^(degree i) * S^(shift i)`. -/
def action {ι : Type*} [Fintype ι] (a : ι → ℂ) (degree shift : ι → ℕ)
    (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i, a i * (n : ℂ)^(degree i) * v (n + shift i)

/-- A polynomial-coefficient annihilator of a nonzero combination of the
companions annihilates the base sequence at every index, provided the
weighted congruences hold. No rationality condition is imposed on the
coefficients of the operator or on those of the combination. -/
theorem transfer {q : ℕ} {ι : Type*} [Fintype ι]
    (f : ℕ → ℚ) (u : Fin q → ℕ → ℚ) (w : Fin q → ℕ) (d : Fin q → ℚ)
    (hw : StrictMono w) (hd : ∀ j, d j ≠ 0)
    (hres : ∀ j k, Tracks (fun p => (p : ℚ)^(w j) * u j (p+k)) (d j * f k))
    (c : Fin q → ℂ) (hc : ∃ j, c j ≠ 0)
    (a : ι → ℂ) (degree shift : ι → ℕ)
    (hzero : ∀ᶠ n : ℕ in atTop,
      action a degree shift (fun k => ∑ j, c j * (u j k : ℂ)) n = 0)
    (b : ℕ) :
    action a degree shift (fun k => (f k : ℂ)) b = 0 := by
  classical
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  obtain ⟨j, hj⟩ := hc
  have hs : s.Nonempty := ⟨j, by simpa [s] using hj⟩
  let t := s.max' hs
  have hct : c t ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hlower {j : Fin q} (hj : c j ≠ 0) (hjt : j ≠ t) : w j < w t :=
    hw (lt_of_le_of_ne (s.le_max' j (by simpa [s] using hj)) hjt)
  let x (ij : ι × Fin q) (p : ℕ) : ℚ :=
    if c ij.2 = 0 then 0 else
      ((p+b : ℕ) : ℚ)^(degree ij.1) * ((p:ℚ)^(w t) * u ij.2 (p+b+shift ij.1))
  let y (ij : ι × Fin q) : ℚ :=
    if ij.2 = t then (b:ℚ)^(degree ij.1) * (d t * f (b+shift ij.1)) else 0
  let A (ij : ι × Fin q) : ℂ := c ij.2 * a ij.1
  have hpoly (i : ι) :
      Tracks (fun p => ((p+b : ℕ) : ℚ)^(degree i)) ((b:ℚ)^(degree i)) := by
    simpa only [Nat.cast_add, zero_add] using
      (Tracks.prime.add (Tracks.const (b:ℚ))).pow (degree i)
  have hxy (ij : ι × Fin q) : Tracks (x ij) (y ij) := by
    obtain ⟨i,j⟩ := ij
    by_cases h : j = t
    · subst j
      simpa only [x, y, if_neg hct, if_true, Nat.add_assoc] using
        (hpoly i).mul (hres t (b+shift i))
    · by_cases hcj : c j = 0
      · simpa only [x, y, if_pos hcj, if_neg h] using Tracks.const 0
      · have hz := (hres j (b+shift i)).higher_weight (hlower hcj h)
        simpa only [x, y, if_neg hcj, if_neg h, mul_zero, Nat.add_assoc] using
          (hpoly i).mul hz
  have heq (p : ℕ) (i : ι) (j : Fin q) :
      x (i,j) p • A (i,j) = (p : ℂ)^(w t) *
        (a i * ((p+b : ℕ) : ℂ)^(degree i) * (c j * (u j (p+b+shift i) : ℂ))) := by
    by_cases h : c j = 0
    · simp [x, A, h]
    · simp [x, A, h, Algebra.smul_def]
      ring
  have hz : ∀ᶠ p in atTop, p.Prime → ∑ ij, x ij p • A ij = 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hzero
    filter_upwards [eventually_ge_atTop N] with p hp _
    calc
      ∑ ij, x ij p • A ij =
          ∑ i, ∑ j, (p : ℂ)^(w t) *
            (a i * ((p+b : ℕ) : ℂ)^(degree i) * (c j * (u j (p+b+shift i) : ℂ))) := by
            rw [Fintype.sum_prod_type]
            simp only [heq]
      _ = (p : ℂ)^(w t) *
          action a degree shift (fun k => ∑ j, c j * (u j k : ℂ)) (p+b) := by
            simp only [action, Finset.mul_sum]
      _ = 0 := by rw [hN (p+b) (by omega), mul_zero]
  have hlim := transfer_linear_relation A hxy hz
  have hy (i : ι) : ∑ j, y (i,j) • A (i,j) =
      (d t : ℂ) * c t * (a i * (b:ℂ)^(degree i) * (f (b+shift i) : ℂ)) := by
    rw [Finset.sum_eq_single t]
    · simp [y, A, Algebra.smul_def]
      ring
    · intro j _ h
      simp [y, h]
    · simp
  have hfinal : (d t : ℂ) * c t * action a degree shift (fun k => (f k : ℂ)) b = 0 := by
    calc
      _ = ∑ i, ∑ j, y (i,j) • A (i,j) := by simp only [hy, action, Finset.mul_sum]
      _ = ∑ ij, y ij • A ij := by rw [Fintype.sum_prod_type]
      _ = 0 := hlim
  exact (mul_eq_zero.mp hfinal).resolve_left (mul_ne_zero (by exact_mod_cast hd t) hct)


/-- The same transfer statement with each polynomial coefficient supplied as
a mathlib polynomial. The offsets may be any finite family of naturals. -/
theorem transfer_polynomial {q : ℕ} {ι : Type*} [Fintype ι]
    (f : ℕ → ℚ) (u : Fin q → ℕ → ℚ) (w : Fin q → ℕ) (d : Fin q → ℚ)
    (hw : StrictMono w) (hd : ∀ j, d j ≠ 0)
    (hres : ∀ j k, Tracks (fun p => (p : ℚ)^(w j) * u j (p+k)) (d j * f k))
    (c : Fin q → ℂ) (hc : ∃ j, c j ≠ 0)
    (Q : ι → Polynomial ℂ) (s : ι → ℕ)
    (hz : ∀ᶠ n : ℕ in atTop,
      ∑ i, (Q i).eval (n:ℂ) * (∑ j, c j * (u j (n+s i) : ℂ)) = 0)
    (b : ℕ) : ∑ i, (Q i).eval (b:ℂ) * (f (b+s i) : ℂ) = 0 := by
  classical
  let I := (i : ι) × (Q i).support
  let a (ik : I) := (Q ik.1).coeff ik.2.val
  let degree (ik : I) := ik.2.val
  let shift (ik : I) := s ik.1
  have expand (v : ℕ → ℂ) (n : ℕ) :
      action a degree shift v n = ∑ i, (Q i).eval (n:ℂ) * v (n+s i) := by
    unfold action
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    exact Finset.sum_coe_sort (Q i).support (fun k => (Q i).coeff k * (n:ℂ)^k * v (n+s i))
  have hz' : ∀ᶠ n : ℕ in atTop,
      action a degree shift (fun k => ∑ j, c j * (u j k : ℂ)) n = 0 := by
    simpa only [expand] using hz
  simpa only [expand] using transfer f u w d hw hd hres c hc a degree shift hz' b

/-- Vanishing of a finite linear combination of sequence germs is eventual
vanishing of the pointwise linear combination. -/
theorem germ_sum_eq_zero_iff {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → ℕ → K) (c : ι → K) :
    (∑ i, c i • (v i : Germ (atTop : Filter ℕ) K)) = 0 ↔
      ∀ᶠ n : ℕ in atTop, ∑ i, c i * v i n = 0 := by
  have h : (Germ.coeAddHom (atTop : Filter ℕ)) (∑ i, c i • v i) =
      ∑ i, c i • (v i : Germ (atTop : Filter ℕ) K) := by rw [map_sum]; rfl
  rw [← h]
  change (((∑ i, c i • v i : ℕ → K) : Germ atTop K) =
    (Germ.ofFun (l := (atTop : Filter ℕ)) (fun _ => (0 : K)))) ↔ _
  rw [Germ.coe_eq]
  simp only [Filter.EventuallyEq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- At a nonzero base value the weighted congruences already force linear
independence of the complex companion germs at infinity, without assuming
the existence of a common recurrence. -/
theorem linearIndependent_germs {q : ℕ}
    (f : ℕ → ℚ) (u : Fin q → ℕ → ℚ) (w : Fin q → ℕ) (d : Fin q → ℚ)
    (hw : StrictMono w) (hd : ∀ j, d j ≠ 0)
    (hres : ∀ j k, Tracks (fun p => (p : ℚ)^(w j) * u j (p+k)) (d j * f k))
    {b : ℕ} (hb : f b ≠ 0) :
    LinearIndependent ℂ (fun j => ((fun n => (u j n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)) := by
  classical
  apply Fintype.linearIndependent_iff.2
  intro c h j
  by_contra hj
  have hz' := (germ_sum_eq_zero_iff (fun i n => (u i n : ℂ)) c).1 h
  have hz'' : ∀ᶠ n : ℕ in atTop, action (fun _ : Unit => (1:ℂ)) (fun _ => 0) (fun _ => 0)
      (fun k => ∑ i, c i * (u i k : ℂ)) n = 0 := by
    simpa [action] using hz'
  have he := transfer f u w d hw hd hres c ⟨j,hj⟩
    (fun _ : Unit => (1:ℂ)) (fun _ => 0) (fun _ => 0) hz'' b
  have hb' : (f b : ℂ) ≠ 0 := by exact_mod_cast hb
  exact hb' (by simpa [action] using he)

/-- Rational-valued companions are also independent as rational solution
germs. This is scalar descent along the injection of rationals into complexes. -/
theorem rational_linearIndependent_germs {q : ℕ}
    (f : ℕ → ℚ) (u : Fin q → ℕ → ℚ) (w : Fin q → ℕ) (d : Fin q → ℚ)
    (hw : StrictMono w) (hd : ∀ j, d j ≠ 0)
    (hres : ∀ j k, Tracks (fun p => (p : ℚ)^(w j) * u j (p+k)) (d j * f k))
    {b : ℕ} (hb : f b ≠ 0) :
    LinearIndependent ℚ (fun j => (u j : Germ (atTop : Filter ℕ) ℚ)) := by
  apply Fintype.linearIndependent_iff.2
  intro c hc i
  have he := (germ_sum_eq_zero_iff u c).1 hc
  have he' : ∀ᶠ n : ℕ in atTop, ∑ j, (c j : ℂ) * (u j n : ℂ) = 0 := by
    filter_upwards [he] with n hn
    exact_mod_cast hn
  have he'' := (germ_sum_eq_zero_iff (fun j n => (u j n : ℂ)) (fun j => (c j : ℂ))).2 he'
  have h := Fintype.linearIndependent_iff.1 (linearIndependent_germs f u w d hw hd hres hb)
    (fun j => (c j : ℂ)) he'' i
  exact_mod_cast h

end BinomialPowerSums.ArithmeticTransfer
