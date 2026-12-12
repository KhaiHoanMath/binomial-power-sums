import BinomialPowerSums.CofactorDegrees
import BinomialPowerSums.CofactorDivisibility
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.CharZero

/-! # Local evaluation in the proof of Theorem A.3

We work over a coefficient ring `O` and an `O`-algebra `R`. The intended
application is `u = n+j`, `R = ℚ[x,y]/(x^r,y^r)`, with `u` acting by
`x+y` and `M = L-j`. The evaluation annihilates the difference
columns and the low shifts. Its surjectivity on the prescribed eigenspace
comes from a polynomial killing every translated evaluation except the
initial one.
-/

namespace BinomialPowerSums.Cofactor

open Finset Polynomial

noncomputable section

variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R]

/-- Product `(z+1)⋯(z+n)`. -/
def rising (z : R) (n : ℕ) : R := ∏ i ∈ range n, (z + (i + 1 : ℕ))

theorem rising_succ (z : R) (n : ℕ) : rising z (n + 1) = rising (z + 1) n * (z + 1) := by
  unfold rising
  rw [prod_range_succ']
  congr 1
  · apply prod_congr rfl
    intro i _
    push_cast
    ring
  · simp

/-- The weight of the evaluation at `x+i`. -/
def weight (x y ε : R) (r M i : ℕ) : R :=
  ε ^ i * (rising (x + i) (M - i) * rising (y + (M - i : ℕ)) i) ^ r

/-- The consecutive-weight identity, with no divisions in the algebra. -/
theorem weight_step (x y ε : R) (r : ℕ) {M i : ℕ} (hi : i < M) :
    weight x y ε r M i * ε * (x + y + M - (x + i)) ^ r =
      weight x y ε r M (i + 1) * (x + (i + 1 : ℕ)) ^ r := by
  have hsub : x + y + M - (x + i) = y + (M - i : ℕ) := by
    rw [Nat.cast_sub hi.le]
    ring
  rw [hsub]
  unfold weight
  rw [show M - i = M - (i + 1) + 1 by omega, rising_succ (x + i), rising_succ _ i,
    pow_succ ε, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, ← add_assoc x,
    ← add_assoc y]
  simp only [mul_pow]
  ring

/-- Local evaluation on the polynomial module. -/
def localEval (x y ε : R) (r M : ℕ) : O[X] →ₗ[O] R :=
  ∑ i ∈ range (M + 1), weight x y ε r M i • (aeval (R := O) (x + i)).toLinearMap

theorem localEval_apply (x y ε : R) (r M : ℕ) (P : O[X]) :
    localEval x y ε r M P = ∑ i ∈ range (M + 1), weight x y ε r M i * aeval (x + i) P := by
  simp [localEval, LinearMap.sum_apply]

/-- Polynomial difference at the largest row. -/
def delta (N ε : O) (r : ℕ) (H : O[X]) : O[X] :=
  C ε * (C N - X) ^ r * H.comp (X + 1) - X ^ r * H

/-- The two endpoints vanish by `x^r = y^r = 0`. -/
theorem localEval_delta {x y : R} (ε : O) {r M : ℕ} {N : O}
    (hx : x ^ r = 0) (hy : y ^ r = 0) (hN : algebraMap O R N = x + y + M) (H : O[X]) :
    localEval x y (algebraMap O R ε) r M (delta N ε r H) = 0 := by
  let e := algebraMap O R ε
  let w := weight x y e r M
  let F (i : ℕ) := if i ≤ M then w i * (x + i) ^ r * aeval (x + i) H else 0
  rw [localEval_apply]
  calc
    _ = ∑ i ∈ range (M + 1), (F (i + 1) - F i) := by
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
      simp only [delta, map_sub, map_mul, aeval_C, map_pow, hN, aeval_X, aeval_comp,
        map_add, map_one, mul_sub, F, if_pos hi']
      congr 1
      · by_cases hit : i < M
        · rw [if_pos (show i + 1 ≤ M from hit), ← mul_assoc, ← mul_assoc,
            weight_step _ _ _ _ hit, Nat.cast_add, Nat.cast_one, ← add_assoc]
        · have : i = M := by omega
          subst i
          rw [if_neg (by omega : ¬ M + 1 ≤ M), show x + y + M - (x + M) = y by ring, hy]
          simp
      · rw [← mul_assoc]
    _ = 0 := by rw [sum_range_sub]; simp [F, hx]

/-- The shift column with falling-factorial length `s = L - qa` and
row step total `b = qa`. -/
def shiftColumn (n N : O) (r s b : ℕ) : O[X] :=
  (C (rising n b) * ∏ i ∈ range s, (C N - X - C (i : O))) ^ r

/-- For `qa<j`, the factor with index `M-i` in the evaluation at
`x+i` is `y`. -/
theorem localEval_low {x y : R} (ε : R) {r M s : ℕ} {N : O}
    (hy : y ^ r = 0) (hN : algebraMap O R N = x + y + M)
    (n : O) (b : ℕ) (hs : M < s) :
    localEval x y ε r M (shiftColumn n N r s b) = 0 := by
  rw [localEval_apply]
  apply sum_eq_zero
  intro i hi
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [shiftColumn, map_pow, map_mul, map_prod, map_sub, aeval_C, hN, aeval_X,
    map_natCast, mul_pow, ← prod_pow]
  have hzero : (∏ k ∈ range s, (x + y + M - (x + i) - k) ^ r) = 0 := by
    apply prod_eq_zero (mem_range.mpr (show M - i < s by omega))
    rw [Nat.cast_sub hi', show x + y + M - (x + i) - (M - (i : R)) = y by ring, hy]
  rw [hzero, mul_zero, mul_zero]

/-- For `qa≥j`, the numerator has a factor `u^r` already over the
coefficient ring. -/
theorem high_shift_dvd (u N : O) (r s : ℕ) {j b : ℕ} (hj : 1 ≤ j) (hb : j ≤ b) :
    C u ^ r ∣ shiftColumn (u - j) N r s b := by
  have h : u ∣ rising (u - j) b := by
    have hk := dvd_prod_of_mem (fun i ↦ u - j + (i + 1 : ℕ))
      (mem_range.mpr (show j - 1 < b by omega))
    simpa [Nat.sub_add_cancel hj, rising] using hk
  exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (map_dvd C h) _) _

/-- Reflection in the midpoint of the largest row. -/
def reflect (N : O) (P : O[X]) : O[X] := P.comp (C N - X)

theorem reflect_reflect (N : O) (P : O[X]) : reflect N (reflect N P) = P := by
  simp [reflect, comp_assoc, sub_comp]

theorem weight_swap {x y ε : R} {M i : ℕ} (r : ℕ) (hi : i ≤ M)
    (σ : R →ₐ[O] R) (hx : σ x = y) (hy : σ y = x) (hε : σ ε = ε) (he : ε ^ 2 = 1) :
    ε ^ M * σ (weight x y ε r M (M - i)) = weight x y ε r M i := by
  have hsign : ε ^ M * ε ^ (M - i) = ε ^ i := by
    calc
      _ = ε ^ (i + 2 * (M - i)) := by rw [← pow_add, show M + (M - i) = i + 2 * (M - i) by omega]
      _ = _ := by rw [pow_add, pow_mul, he, one_pow, mul_one]
  have hmap (a : R) (n : ℕ) : σ (rising a n) = rising (σ a) n := by
    simp [rising, map_prod]
  simp only [weight, Nat.sub_sub_self hi, map_mul, map_pow, hmap, hε, hx, hy, map_add, map_natCast]
  rw [← mul_assoc, hsign, mul_comm (rising (y + (M - i : ℕ)) i)]

theorem localEval_reflect {x y ε : R} {N : O} (r M : ℕ)
    (hN : algebraMap O R N = x + y + M) (σ : R →ₐ[O] R)
    (hx : σ x = y) (hy : σ y = x) (hε : σ ε = ε) (he : ε ^ 2 = 1) (P : O[X]) :
    localEval x y ε r M (reflect N P) = ε ^ M * σ (localEval x y ε r M P) := by
  rw [localEval_apply, localEval_apply, map_sum, mul_sum]
  conv_rhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.add_sub_cancel, map_mul, ← mul_assoc, weight_swap r hi' σ hx hy hε he,
    ← aeval_algHom_apply, map_add, hx, map_natCast, reflect, aeval_comp, map_sub,
    aeval_C, hN, aeval_X, Nat.cast_sub hi']
  rw [show x + y + M - (x + i) = y + (M - (i : R)) by ring]

/-- The factor killing the evaluations at all positive shifts. -/
def isolate (O : Type*) [CommRing O] (r M : ℕ) : O[X] :=
  (∏ i ∈ range M, (X - C ((i + 1 : ℕ) : O))) ^ r

theorem isolate_eval_zero {x : R} {r M i : ℕ} (hx : x ^ r = 0) (hi : i ∈ range (M + 1))
    (hi0 : i ≠ 0) : aeval (x + i) (isolate O r M) = 0 := by
  have hi' := mem_range.mp hi
  simp only [isolate, map_pow, map_prod, map_sub, aeval_X, map_natCast, ← prod_pow]
  apply prod_eq_zero (mem_range.mpr (show i - 1 < M by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i), add_sub_cancel_right, hx]

theorem isolate_natDegree [Nontrivial O] (r M : ℕ) :
    (isolate O r M).natDegree ≤ r * M := by
  unfold isolate
  apply natDegree_pow_le_of_le
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]

theorem localEval_isolate {x : R} (y ε : R) {r : ℕ} (M : ℕ) (hx : x ^ r = 0) (P : O[X]) :
    localEval x y ε r M (isolate O r M * P) =
      (rising x M ^ r * aeval x (isolate O r M)) * aeval x P := by
  rw [localEval_apply, sum_eq_single_of_mem 0 (by simp)]
  · simp [weight, rising, mul_assoc]
  · intro i hi hi0
    rw [map_mul, isolate_eval_zero hx hi hi0, zero_mul, mul_zero]

/-- Interpolate the desired value at the initial term. Degree below
`r * (M+1)` suffices. The unit assumption is automatic for a ℚ-algebra. -/
theorem localEval_onto [Nontrivial O] {x : R} (y ε : R) {r : ℕ} (M : ℕ)
    (hr : 0 < r) (hx : x ^ r = 0) (hgen : Function.Surjective (aeval (R := O) x))
    (hunit : ∀ i < M, IsUnit ((i + 1 : ℕ) : R)) (z : R) :
    ∃ P : O[X], P.natDegree < r * (M + 1) ∧ localEval x y ε r M P = z := by
  have hnil : IsNilpotent x := ⟨r, hx⟩
  have hw : IsUnit (rising x M) := by
    unfold rising
    exact IsUnit.prod_iff.mpr fun i hi ↦
      hnil.isUnit_add_right_of_commute (hunit i (mem_range.mp hi)) (Commute.all _ _)
  have hi : IsUnit (aeval x (isolate O r M)) := by
    simp only [isolate, map_pow, map_prod, map_sub, aeval_X, map_natCast]
    apply IsUnit.pow
    apply IsUnit.prod_iff.mpr
    intro i hi
    rw [sub_eq_add_neg]
    exact hnil.isUnit_add_right_of_commute (hunit i (mem_range.mp hi)).neg (Commute.all _ _)
  have hu := (hw.pow r).mul hi
  obtain ⟨b, hb⟩ := hu.dvd (a := z)
  obtain ⟨Q, hQ⟩ := hgen b
  have hne : (X : O[X]) ^ r ≠ 1 := by
    intro h
    have := congrArg natDegree h
    simp [hr.ne'] at this
  have hdeg := natDegree_modByMonic_lt Q (monic_X_pow r) hne
  rw [natDegree_X_pow] at hdeg
  refine ⟨isolate O r M * (Q %ₘ X ^ r), ?_, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one]
    exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt (isolate_natDegree r M) hdeg)
  · have hv := congrArg (aeval x) (modByMonic_add_div Q (X ^ r))
    rw [map_add, map_mul, map_pow, aeval_X, hx, zero_mul, add_zero, hQ] at hv
    rw [localEval_isolate _ _ _ hx, hv, ← hb]

/-- On reflection-invariant polynomials the image is precisely the
`ε ^ M` eigenspace. The degree bound holds even after averaging. -/
theorem localEval_invariant_iff [Nontrivial O] {x y ε : R} {N : O} {r : ℕ}
    (M : ℕ) (hr : 0 < r) (hx : x ^ r = 0) (hgen : Function.Surjective (aeval (R := O) x))
    (hunit : ∀ i < M, IsUnit ((i + 1 : ℕ) : R)) (h2 : IsUnit (2 : O))
    (hN : algebraMap O R N = x + y + M) (σ : R →ₐ[O] R)
    (hsx : σ x = y) (hsy : σ y = x) (hε : σ ε = ε) (he : ε ^ 2 = 1) (z : R) :
    (∃ P : O[X], P.natDegree < r * (M + 1) ∧ reflect N P = P ∧
      localEval x y ε r M P = z) ↔ σ z = ε ^ M * z := by
  have hs : ε ^ M * ε ^ M = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, he, one_pow]
  constructor
  · rintro ⟨P, _, hp, rfl⟩
    have h := localEval_reflect r M hN σ hsx hsy hε he P
    rw [hp] at h
    have h' := congrArg (ε ^ M * ·) h
    rw [← mul_assoc, hs, one_mul] at h'
    exact h'.symm
  · intro hz
    obtain ⟨P, hdeg, hP⟩ := localEval_onto y ε M hr hx hgen hunit z
    obtain ⟨c, hc⟩ := h2.dvd (a := 1)
    refine ⟨c • (P + reflect N P), ?_, ?_, ?_⟩
    · apply (natDegree_smul_le _ _).trans_lt
      apply (natDegree_add_le _ _).trans_lt
      unfold reflect
      refine max_lt hdeg (natDegree_comp_le.trans_lt ?_)
      have hlin : (C N - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left _ hlin).trans_lt (by simpa using hdeg)
    · rw [smul_eq_C_mul]
      unfold reflect
      rw [mul_comp, C_comp, add_comp, comp_assoc, sub_comp, C_comp, X_comp,
        sub_sub_cancel, comp_X, add_comm]
    · rw [map_smul, map_add, localEval_reflect r M hN σ hsx hsy hε he, hP, hz,
        ← mul_assoc, hs, one_mul, ← two_smul O z, smul_smul, mul_comm c, ← hc, one_smul]

/-- Coefficient coordinates in the even powers of `X-c`. -/
def evenCoordinates (c : O) (n : ℕ) : O[X] →ₗ[O] (Fin n → O) where
  toFun P i := (P.comp (X + C c)).coeff (2 * i.val)
  map_add' P Q := by ext i; simp [add_comp]
  map_smul' d P := by ext i; simp [smul_comp]

/-- Reassemble the polynomial from the even coefficients. -/
def evenPolynomial (c : O) (n : ℕ) : (Fin n → O) →ₗ[O] O[X] where
  toFun v := ∑ i : Fin n, C (v i) * (X - C c) ^ (2 * i.val)
  map_add' v w := by simp [add_mul, sum_add_distrib]
  map_smul' d v := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul,
      mul_sum, mul_assoc]

private theorem even_sum {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (hf : ∀ i, f (2 * i + 1) = 0) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      hf, add_zero, ih, sum_range_succ]

/-- Within the required degree range the even coefficients recover every
invariant polynomial over the coefficient ring. -/
theorem evenPolynomial_coordinates [IsDomain O] [CharZero O]
    (c : O) (n : ℕ) (P : O[X]) (hP : P.natDegree < 2 * n) (he : reflect (2*c) P = P) :
    evenPolynomial c n (evenCoordinates c n P) = P := by
  let Q := P.comp (X + C c)
  have hd : Q.natDegree < 2 * n :=
    natDegree_comp_le.trans_lt (by simpa using hP)
  have heQ : Q.comp (C (-1 : O) * X) = Q := by
    dsimp only [Q]
    rw [comp_assoc, add_comp, X_comp, C_comp]
    conv_rhs => rw [← he, reflect, comp_assoc, sub_comp, C_comp, X_comp]
    congr 1
    rw [map_mul, map_ofNat, map_neg, map_one]
    ring
  have hodd (i : ℕ) : Q.coeff (2 * i + 1) = 0 := by
    have h := congrArg (fun p : O[X] ↦ p.coeff (2 * i + 1)) heQ
    rw [comp_C_mul_X_coeff, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one] at h
    exact add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp h)
  have hQ : Q = ∑ i : Fin n, C (Q.coeff (2 * i.val)) * X ^ (2 * i.val) := by
    refine (Q.as_sum_range_C_mul_X_pow' hd).trans ?_
    rw [even_sum (fun i ↦ C (Q.coeff i) * X ^ i) (by intro i; simp [hodd]) n]
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ C (Q.coeff (2 * i)) * X ^ (2 * i)) n).symm
  have h := congrArg (fun p : O[X] ↦ p.comp (X - C c)) hQ
  conv_lhs at h => rw [show Q = P.comp (X + C c) by rfl, comp_assoc, add_comp,
    X_comp, C_comp, sub_add_cancel, comp_X]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp] at h
  exact h.symm

/-- The actual matrix at a negative row. The first columns are averages
of shifts with their reflections, the rest are differences. -/
def cofactorColumn {n : ℕ} (u N ε d : O) (r q m j : ℕ)
    (H : Fin (n + 1) → O[X]) (b : Fin (n + 1)) : O[X] :=
  if b.val ≤ m then
    let Y := shiftColumn (u - j) N r (q * m - q * b.val) (q * b.val)
    d • (Y + reflect N Y)
  else delta N ε r (H b)

/-- Application to the polynomial matrix. The cyclic decomposition is
encoded by a linear map `T` onto the cyclic quotients whose restriction
to the required parity eigenspace is surjective. The remaining column
hypotheses are degree and reflection bounds. -/
theorem polynomial_cofactor_dvd [IsDomain O] [CharZero O]
    {n r m q j : ℕ} (u c ε d : O) (x y : R) (H : Fin (n + 1) → O[X]) (a : Fin (n + 1))
    (hr : 0 < r) (hn : m ≤ n) (ha : a.val ≤ m) (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r + 1) / 2 else r / 2)
    (hj : 1 ≤ j) (hL : j ≤ q * m) (hsize : r * (q * m) < 2 * n)
    (hx : x ^ r = 0) (hy : y ^ r = 0)
    (hgen : Function.Surjective (aeval (R := O) x))
    (hunit : ∀ i < q * m - j, IsUnit ((i + 1 : ℕ) : R)) (h2 : IsUnit (2 : O))
    (hN : algebraMap O R (2*c) = x + y + (q * m - j : ℕ))
    (σ : R →ₐ[O] R) (hsx : σ x = y) (hsy : σ y = x) (he : ε ^ 2 = 1)
    (T : R →ₗ[O] CyclicRows u (lengths r q (q * m - j)))
    (hT : ∀ z, ∃ w, σ w = algebraMap O R ε ^ (q * m - j) * w ∧ T w = z)
    (hdeg : ∀ b, (cofactorColumn u (2*c) ε d r q m j H b).natDegree < 2*n)
    (hinv : ∀ b, reflect (2*c) (cofactorColumn u (2*c) ε d r q m j H b) =
      cofactorColumn u (2*c) ε d r q m j H b) :
    let A : Matrix (Fin n) (Fin (n + 1)) O := Matrix.of fun i b ↦
      evenCoordinates c n (cofactorColumn u (2*c) ε d r q m j H b) i
    u ^ (commonOrder r q (q*m-j) + residualOrder r q (q*m-j) a.val j) ∣
      (A.submatrix id a.succAbove).det := by
  intro A
  let e := algebraMap O R ε
  let M := q * m - j
  let φ := localEval (O := O) x y e r M
  let Φ := T.comp (φ.comp (evenPolynomial c n))
  have he' : e ^ 2 = 1 := by unfold e; rw [← map_pow, he, map_one]
  have hσ : σ e = e := σ.commutes ε
  have hΦ : Function.Surjective Φ := by
    intro z
    obtain ⟨w, hw, htw⟩ := hT z
    obtain ⟨P, hP, hi, hp⟩ :=
      (localEval_invariant_iff M hr hx hgen hunit h2 hN σ hsx hsy hσ he' w).mpr hw
    have hbound : P.natDegree < 2*n :=
      hP.trans_le ((Nat.mul_le_mul_left r (show M+1 ≤ q*m by unfold M; omega)).trans hsize.le)
    refine ⟨evenCoordinates c n P, ?_⟩
    change T (φ (evenPolynomial c n (evenCoordinates c n P))) = z
    rw [evenPolynomial_coordinates c n P hbound hi, show φ P = w from hp, htw]
  apply cofactor_dvd u A a hn ha hq hm hj hL Φ hΦ
  · intro b hb hbig i
    obtain ⟨P, hP⟩ := high_shift_dvd u (2*c) r (q*m - q*b.val) hj hbig
    change u^r ∣ evenCoordinates c n (cofactorColumn u (2*c) ε d r q m j H b) i
    simp only [cofactorColumn, if_pos hb, hP, ← C_pow, ← smul_eq_C_mul, reflect, smul_comp,
      ← smul_add, map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · intro b hb
    change T (φ (evenPolynomial c n (evenCoordinates c n
      (cofactorColumn u (2*c) ε d r q m j H b)))) = 0
    rw [evenPolynomial_coordinates c n _ (hdeg b) (hinv b)]
    suffices φ (cofactorColumn u (2*c) ε d r q m j H b) = 0 by rw [this, map_zero]
    by_cases hbm : b.val ≤ m
    · have hs : M < q * m - q * b.val := by unfold M; omega
      have hlow := localEval_low e hy hN (u - j) (q * b.val) hs
      simp only [cofactorColumn, if_pos hbm, φ, map_smul, map_add,
        localEval_reflect r M hN σ hsx hsy hσ he']
      rw [hlow, map_zero, mul_zero, add_zero, smul_zero]
    · rw [cofactorColumn, if_neg hbm]
      exact localEval_delta ε hx hy hN (H b)

/-- The difference columns use the powers about the half-integer
midpoint `c + d`, where `2*c = N` and `2*d = 1`. -/
def powers (c d : O) (r q : ℕ) {n : ℕ} (b : Fin (n + 1)) : O[X] :=
  (X - C (c + d)) ^ (2 * (b.val - 1) + (r + (2 - q)) % 2 - r)

theorem reflected_delta (ε c d : O) (r s : ℕ)
    (hd : 2*d = 1) (hε : ε^2 = 1) (hs : (-1:O)^s = -ε) :
    let H := (X - C (c + d)) ^ s
    reflect (2*c) (delta (2*c) ε r H) = delta (2*c) ε r H := by
  intro H
  let J := C (2*c) - X
  have h2 : 2 * C d = 1 := by rw [← map_ofNat C 2, ← map_mul, hd, map_one]
  have hs' : (-1 : O[X]) ^ s = -C ε := by
    simpa only [map_pow, map_neg, map_one] using congrArg C hs
  have h0 : J - C (c + d) = (-1) * (X + 1 - C (c + d)) := by
    dsimp [J]
    rw [map_add, map_mul, map_ofNat, neg_one_mul]
    conv_rhs => rw [← h2]
    ring
  have h1 : J + 1 - C (c + d) = (-1) * (X - C (c + d)) := by
    dsimp [J]
    rw [map_add, map_mul, map_ofNat]
    conv_lhs => rw [← h2]
    ring
  have hH : H.comp J = -C ε * H.comp (X + 1) := by
    dsimp [H]
    rw [pow_comp, sub_comp, X_comp, C_comp, h0, mul_pow, hs', pow_comp, sub_comp, X_comp, C_comp]
  have hH' : (H.comp (X + 1)).comp J = -C ε * H := by
    rw [comp_assoc, add_comp, X_comp, one_comp]
    dsimp [H]
    rw [pow_comp, sub_comp, X_comp, C_comp, h1, mul_pow, hs']
  have hj : J.comp J = X := by simp [J, sub_comp]
  have hsq : C ε ^ 2 = 1 := by rw [← map_pow, hε, map_one]
  have hneg : C ε * X ^ r * (-C ε * H) = -(X ^ r * H) := by
    calc
      _ = -(C ε ^ 2) * (X ^ r * H) := by ring
      _ = _ := by rw [hsq]; ring
  change (C ε * J ^ r * H.comp (X + 1) - X ^ r * H).comp J =
    C ε * J ^ r * H.comp (X + 1) - X ^ r * H
  rw [sub_comp, mul_comp, mul_comp, C_comp, pow_comp, hj, hH', hneg,
    mul_comp, pow_comp, X_comp, hH]
  ring

theorem cofactorColumn_invariant {n r q m j : ℕ} (u c d ε : O)
    (hq : q = 1 ∨ q = 2) (hm : m = if q = 1 then (r+1)/2 else r/2)
    (hd : 2*d = 1) (he : ε = if q = 1 then 1 else -1) (b : Fin (n+1)) :
    reflect (2*c) (cofactorColumn u (2*c) ε d r q m j (powers c d r q) b) =
      cofactorColumn u (2*c) ε d r q m j (powers c d r q) b := by
  unfold cofactorColumn
  split
  · have hsymm (P : O[X]) : reflect (2*c) (d • (P + reflect (2*c) P)) =
         d • (P + reflect (2*c) P) := by
      unfold reflect
      rw [smul_comp, add_comp, comp_assoc, sub_comp, C_comp, X_comp, sub_sub_cancel,
        comp_X, add_comm]
    exact hsymm _
  · rename_i hb
    let s := 2 * (b.val - 1) + (r + (2 - q)) % 2 - r
    have hpar : s % 2 = 2 - q := by
      unfold s
      rcases hq with rfl | rfl <;> norm_num at hm ⊢ <;> omega
    have hs : (-1 : O)^s = -ε := by
      calc
        _ = (-1 : O) ^ (s%2 + 2*(s/2)) := by rw [Nat.mod_add_div]
        _ = _ := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, hpar, he]
          rcases hq with rfl | rfl <;> norm_num
    exact reflected_delta ε c d r s hd (by rw [he]; split <;> simp) hs

theorem shiftColumn_degree [Nontrivial O] (n N : O) (r s b : ℕ) :
    (shiftColumn n N r s b).natDegree ≤ r * s := by
  unfold shiftColumn
  apply natDegree_pow_le_of_le
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range s, 1 := by
      apply sum_le_sum
      intro i _
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (by simp))
        (by simp))
    _ = _ := by simp

theorem delta_degree [Nontrivial O] (N ε : O) (r : ℕ) (H : O[X]) :
    (delta N ε r H).natDegree ≤ r + H.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le_of_le
    · apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add]
      have hlin : (C N - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left r hlin)
    · have hlin : (X + 1 : O[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
      exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans (by simp))
  · exact natDegree_mul_le.trans (by simp)

theorem cofactorColumn_degree [Nontrivial O] {n r q m j : ℕ} (u c d ε : O)
    (hq : q = 1 ∨ q = 2) (hm : m = if q = 1 then (r+1)/2 else r/2)
    (hsize : r * (q * m) < 2 * n) (b : Fin (n+1)) :
    (cofactorColumn u (2*c) ε d r q m j (powers c d r q) b).natDegree < 2*n := by
  unfold cofactorColumn
  split
  · let Y := shiftColumn (u - j) (2*c) r (q*m - q*b.val) (q*b.val)
    have hY : Y.natDegree < 2*n :=
      (shiftColumn_degree _ _ _ _ _).trans_lt
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt hsize)
    apply (natDegree_smul_le _ _).trans_lt
    apply (natDegree_add_le _ _).trans_lt
    apply max_lt hY
    unfold reflect
    apply natDegree_comp_le.trans_lt
    have hlin : (C (2*c) - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_X]; decide)
    exact (Nat.mul_le_mul_left _ hlin).trans_lt (by simpa using hY)
  · rename_i hb
    apply (delta_degree _ _ _ _).trans_lt
    rw [powers, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
    rcases hq with rfl | rfl <;> norm_num at hm ⊢ <;> omega

/-- Local divisibility for the specified centered matrix of Theorem A.3.
The coefficient ring can be `ℚ[n]` itself. The remaining geometric input
is a cyclic presentation of the parity eigenspace in the local algebra.
The center is `c = (n + q*m)/2` and `d = 1/2`. -/
theorem centered_cofactor_dvd [IsDomain O] [CharZero O] [Algebra ℚ O]
    {n r m q j : ℕ} (u c ε d : O) (x y : R) (a : Fin (n + 1))
    (hr : 0 < r) (hn : m ≤ n) (ha : a.val ≤ m) (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r + 1) / 2 else r / 2)
    (hj : 1 ≤ j) (hL : j ≤ q * m) (hsize : r * (q * m) < 2 * n)
    (hd : 2*d = 1) (hε : ε = if q = 1 then 1 else -1)
    (hc : 2*c = u + (q*m-j : ℕ)) (hu : algebraMap O R u = x + y)
    (hx : x ^ r = 0) (hy : y ^ r = 0)
    (hgen : Function.Surjective (aeval (R := O) x))
    (σ : R →ₐ[O] R) (hsx : σ x = y) (hsy : σ y = x)
    (T : R →ₗ[O] CyclicRows u (lengths r q (q * m - j)))
    (hT : ∀ z, ∃ w, σ w = algebraMap O R ε ^ (q * m - j) * w ∧ T w = z) :
    let A : Matrix (Fin n) (Fin (n + 1)) O := Matrix.of fun i b ↦
      evenCoordinates c n (cofactorColumn u (2*c) ε d r q m j (powers c d r q) b) i
    u ^ (commonOrder r q (q*m-j) + residualOrder r q (q*m-j) a.val j) ∣
      (A.submatrix id a.succAbove).det := by
  have hunit (k : ℕ) (hk : k ≠ 0) : IsUnit (k : O) := by
    have h : IsUnit (k : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk)
    simpa only [map_natCast] using h.map (algebraMap ℚ O)
  have huR (i : ℕ) (_ : i < q * m - j) : IsUnit ((i + 1 : ℕ) : R) := by
    simpa only [map_natCast] using (hunit (i+1) (Nat.succ_ne_zero _)).map (algebraMap O R)
  have htwo : IsUnit (2 : O) := by simpa using hunit 2 (by decide)
  have hN : algebraMap O R (2*c) = x + y + (q*m-j : ℕ) := by
    rw [hc, map_add, map_natCast, hu]
  have he : ε ^ 2 = 1 := by rw [hε]; split <;> simp
  exact polynomial_cofactor_dvd u c ε d x y (powers c d r q) a hr hn ha hq hm hj hL hsize
    hx hy hgen huR htwo hN σ hsx hsy he T hT
    (cofactorColumn_degree u c d ε hq hm hsize)
    (cofactorColumn_invariant u c d ε hq hm hd hε)

end

end BinomialPowerSums.Cofactor

/-! # Total degree of the centered polynomial columns

The coefficient of the `k`-th power of the summation variable in a
bivariate polynomial of total degree `d` has degree at most `d - k`
in the row variable. We retain the vanishing requirement for `k > d`.
-/

namespace BinomialPowerSums.Cofactor
open Finset Polynomial
noncomputable section

/-- Total degree at most `d` in the two variables. -/
def TotalLE (P : ℚ[X][X]) (d : ℕ) : Prop :=
  ∀ i : ℕ, P.coeff i ≠ 0 → (P.coeff i).natDegree + i ≤ d

namespace TotalLE

variable {P Q : ℚ[X][X]} {a b : ℕ}

theorem mono (h : TotalLE P a) (hab : a ≤ b) : TotalLE P b :=
  fun i hi ↦ (h i hi).trans hab

theorem zero (d : ℕ) : TotalLE 0 d := by simp [TotalLE]

theorem constant {p : ℚ[X]} (h : p.natDegree ≤ a) : TotalLE (C p) a := by
  rintro (_ | i) hi
  · simpa using h
  · simp at hi

theorem one : TotalLE 1 0 := by
  simpa only [map_one] using constant (p := (1 : ℚ[X])) (a := 0) (by simp)

theorem variableX : TotalLE X 1 := by
  intro i hi
  by_cases h : i = 1
  · simp [h]
  · simp [coeff_X, Ne.symm h] at hi

theorem add (hp : TotalLE P a) (hq : TotalLE Q a) : TotalLE (P + Q) a := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h : P.coeff i = 0
  · rw [h, zero_add] at hi ⊢
    exact hq i hi
  by_cases k : Q.coeff i = 0
  · rw [k, add_zero]
    exact hp i h
  have h1 := hp i h
  have h2 := hq i k
  have h3 := natDegree_add_le (P.coeff i) (Q.coeff i)
  omega

theorem neg (hp : TotalLE P a) : TotalLE (-P) a := by
  intro i hi
  simp only [coeff_neg, ne_eq, neg_eq_zero, natDegree_neg] at hi ⊢
  exact hp i hi

theorem sub (hp : TotalLE P a) (hq : TotalLE Q a) : TotalLE (P - Q) a := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

private theorem sum_terms {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) {d i : ℕ}
    (h : ∀ x ∈ s, f x ≠ 0 → (f x).natDegree + i ≤ d) (hs : ∑ x ∈ s, f x ≠ 0) :
    (∑ x ∈ s, f x).natDegree + i ≤ d := by
  obtain ⟨y, hy, hne⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hid := h y hy hne
  suffices hh : (∑ x ∈ s, f x).natDegree ≤ d - i by omega
  apply natDegree_sum_le_of_forall_le
  intro x hx
  by_cases hz : f x = 0
  · simp [hz]
  exact Nat.le_sub_of_add_le (h x hx hz)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X][X]) (h : ∀ i ∈ s, TotalLE (f i) a) :
    TotalLE (∑ i ∈ s, f i) a := by
  intro i hi
  rw [finsetSum_coeff] at hi ⊢
  exact sum_terms _ _ (fun x hx ↦ h x hx i) hi

theorem mul (hp : TotalLE P a) (hq : TotalLE Q b) : TotalLE (P * Q) (a + b) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  refine sum_terms _ _ ?_ hk
  rintro ⟨i,j⟩ hij h
  have he : i + j = k := mem_antidiagonal.mp hij
  have h1 := hp i (left_ne_zero_of_mul h)
  have h2 := hq j (right_ne_zero_of_mul h)
  have h3 := natDegree_mul_le (p := P.coeff i) (q := Q.coeff j)
  change (P.coeff i * Q.coeff j).natDegree + k ≤ a + b
  omega

theorem pow (hp : TotalLE P a) (r : ℕ) : TotalLE (P ^ r) (r * a) := by
  induction r with
  | zero => rw [pow_zero, zero_mul]; exact one
  | succ r ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hp

theorem product (s : ℕ) (f : ℕ → ℚ[X][X]) (hf : ∀ i, TotalLE (f i) 1) :
    TotalLE (∏ i ∈ range s, f i) s := by
  induction s with
  | zero => rw [range_zero, prod_empty]; exact one
  | succ s ih => rw [prod_range_succ]; exact ih.mul (hf s)

/-- Substitution by a linear form preserves the total degree bound. -/
theorem comp (hp : TotalLE P a) (hq : TotalLE Q 1) : TotalLE (P.comp Q) a := by
  have he := congrArg (fun f : ℚ[X][X] ↦ f.comp Q) P.as_sum_range_C_mul_X_pow
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp] at he
  rw [he]
  apply sum
  intro i _
  by_cases h : P.coeff i = 0
  · rw [h, map_zero, zero_mul]
    exact zero _
  exact ((constant (le_refl (P.coeff i).natDegree)).mul (hq.pow i)).mono
    (by rw [Nat.mul_one]; exact hp i h)

end TotalLE

namespace TotalLE

theorem scale {P : ℚ[X][X]} {p : ℚ[X]} {a : ℕ} (h : TotalLE P a) (hp : p.natDegree ≤ 0) :
    TotalLE (p • P) a := by
  rw [smul_eq_C_mul]
  simpa only [zero_add] using (constant hp).mul h

theorem reflected {P : ℚ[X][X]} {N : ℚ[X]} {a : ℕ} (h : TotalLE P a)
    (hN : N.natDegree ≤ 1) : TotalLE (reflect N P) a :=
  h.comp ((constant hN).sub variableX)

theorem rising_degree {p : ℚ[X]} (hp : p.natDegree ≤ 1) (b : ℕ) :
    (rising p b).natDegree ≤ b := by
  unfold rising
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range b, 1 := by
      apply sum_le_sum
      intro i _
      exact (natDegree_add_le _ _).trans (max_le hp (by rw [natDegree_natCast]; decide))
    _ = _ := by simp

theorem shift {p N : ℚ[X]} (hp : p.natDegree ≤ 1) (hN : N.natDegree ≤ 1)
    (r s b : ℕ) : TotalLE (shiftColumn p N r s b) (r * (b+s)) := by
  unfold shiftColumn
  apply TotalLE.pow
  apply (constant (rising_degree hp b)).mul
  apply product
  intro i
  exact ((constant hN).sub variableX).sub (constant (by simp))

theorem difference {N ε : ℚ[X]} (hN : N.natDegree ≤ 1) (hε : ε.natDegree ≤ 0)
    {H : ℚ[X][X]} {s : ℕ} (hH : TotalLE H s) (r : ℕ) :
    TotalLE (delta N ε r H) (r + s) := by
  have hr : TotalLE ((C N - X) ^ r : ℚ[X][X]) r := by
    simpa only [Nat.mul_one] using ((constant hN).sub variableX).pow r
  have he : TotalLE (C ε * (C N - X) ^ r : ℚ[X][X]) r := by
    simpa only [zero_add] using (constant hε).mul hr
  have hx : TotalLE (X ^ r) r := by simpa only [Nat.mul_one] using variableX.pow r
  exact (he.mul (hH.comp (variableX.add (one.mono (Nat.zero_le 1))))).sub (hx.mul hH)

end TotalLE

/-- The centered polynomial matrix over `ℚ[n]`. The shift columns are
numbered `0,...,m` before deleting column `a`. -/
def centeredMatrix (r q m n : ℕ) (c d ε : ℚ[X]) :
    Matrix (Fin n) (Fin (n + 1)) ℚ[X] :=
  Matrix.of fun i b ↦ evenCoordinates c n
    (cofactorColumn X (2*c) ε d r q m 0 (powers c d r q) b) i

/-- The entry bounds used in the raw degree estimate, proved directly
for the centered polynomial matrix. -/
theorem entry_degree {r q m n : ℕ} (c d ε : ℚ[X]) (a : Fin (n + 1))
    (hc : c.natDegree ≤ 1) (hd : d.natDegree ≤ 0) (hε : ε.natDegree ≤ 0)
    (hq : q = 1 ∨ q = 2) (hm : m = if q = 1 then (r+1)/2 else r/2)
    (ha : a.val ≤ m) (i b : Fin n)
    (hne : centeredMatrix r q m n c d ε i (a.succAbove b) ≠ 0) :
    ((centeredMatrix r q m n c d ε i (a.succAbove b)).natDegree : ℤ) ≤
      columnWeight r q m b.val - 2*(i.val : ℤ) := by
  let B := a.succAbove b
  let P := cofactorColumn X (2*c) ε d r q m 0 (powers c d r q) B
  have hN : (2 * c).natDegree ≤ 1 := natDegree_mul_le.trans (by simpa using hc)
  have hX : TotalLE (X + C c) 1 := TotalLE.variableX.add (TotalLE.constant hc)
  have hB : B.val = if b.val < a.val then b.val else b.val + 1 := by
    by_cases h : b.val < a.val <;> simp [B, Fin.succAbove, Fin.lt_def, h]
  have hb : B.val ≤ m ↔ b.val < m := by rw [hB]; split <;> omega
  change (((P.comp (X + C c)).coeff (2*i.val)).natDegree : ℤ) ≤ _
  change (P.comp (X + C c)).coeff (2*i.val) ≠ 0 at hne
  unfold columnWeight
  by_cases h : b.val < m
  · rw [if_pos h]
    have hb' := hb.mpr h
    have hy := TotalLE.shift (p := X - (↑(0 : ℕ) : ℚ[X])) (by simp)
      hN r (q*m - q*B.val) (q*B.val)
    rw [Nat.add_sub_of_le (Nat.mul_le_mul_left q hb')] at hy
    have hp : TotalLE P (r * (q*m)) := by
      unfold P; rw [cofactorColumn, if_pos hb']
      exact (hy.add (hy.reflected hN)).scale hd
    have hdeg := hp.comp hX (2*i.val) hne
    have h' := Int.ofNat_le.mpr hdeg
    push_cast at h'
    omega
  · rw [if_neg h]
    have hb' : ¬ B.val ≤ m := mt hb.mp h
    have hbval : B.val - 1 = b.val := by rw [hB, if_neg (by omega : ¬ b.val < a.val)]; omega
    let s := 2 * (B.val - 1) + (r + (2 - q)) % 2 - r
    have hs : r + s = 2 * b.val + (r + 2 - q) % 2 := by
      unfold s
      rcases hq with rfl | rfl <;> norm_num at hm ⊢ <;> omega
    have hlin : TotalLE (X - C (c + d)) 1 :=
      TotalLE.variableX.sub (TotalLE.constant ((natDegree_add_le _ _).trans
        (max_le hc (by omega))))
    have hh : TotalLE (powers c d r q B) s := by
      simpa only [powers, s, Nat.mul_one] using hlin.pow s
    have hp : TotalLE P (r + s) := by
      unfold P; rw [cofactorColumn, if_neg hb']
      exact TotalLE.difference hN hε hh r
    have hdeg := hp.comp hX (2*i.val) hne
    rw [hs] at hdeg
    omega

/-- Degree bound and residual divisibility for the specified polynomial
minor. The only local input is the presentation of the truncated
two-variable algebra and its parity quotients, for each `M = L - j`. -/
theorem centered_minor_estimate {r q m n : ℕ}
    (c d ε : ℚ[X]) (a : Fin (n + 1))
    (hr : 0 < r) (hn : m ≤ n) (ha : a.val ≤ m) (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r + 1) / 2 else r / 2)
    (hN : n = r*(q*m)/2 + 1)
    (hc : 2*c = X + ((q*m : ℕ) : ℚ[X])) (hd : 2*d = 1) (hε : ε = if q = 1 then 1 else -1)
    {R : ℕ → Type*} [∀ M, CommRing (R M)] [∀ M, Algebra ℚ[X] (R M)]
    (x y : ∀ M, R M) (σ : ∀ M, R M →ₐ[ℚ[X]] R M)
    (T : ∀ M, R M →ₗ[ℚ[X]] CyclicRows (rowFactor (q*m) M) (lengths r q M))
    (hu : ∀ M < q*m, algebraMap ℚ[X] (R M) (rowFactor (q*m) M) = x M + y M)
    (hx : ∀ M < q*m, (x M)^r = 0) (hy : ∀ M < q*m, (y M)^r = 0)
    (hgen : ∀ M < q*m, Function.Surjective (aeval (R := ℚ[X]) (x M)))
    (hsx : ∀ M < q*m, σ M (x M) = y M) (hsy : ∀ M < q*m, σ M (y M) = x M)
    (hT : ∀ M < q*m, ∀ z, ∃ w, σ M w = algebraMap ℚ[X] (R M) ε ^ M * w ∧ T M w = z) :
    let P := ((centeredMatrix r q m n c d ε).submatrix id a.succAbove).det
    ∃ Q : ℚ[X], P = factorProduct (q*m) (commonOrder r q) * Q ∧
      factorProduct (q*m) (fun M ↦ residualOrder r q M a.val (q*m-M)) ∣ Q ∧
      (P ≠ 0 → (Q.natDegree : ℤ) ≤ degreeAfterCancellation r q m) := by
  have hhalf : C (1/2 : ℚ) * (2 : ℚ[X]) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  have hc' : c.natDegree ≤ 1 := by
    rw [show c = C (1/2 : ℚ) * (X + ((q*m : ℕ) : ℚ[X])) by
      rw [← hc, ← mul_assoc, hhalf, one_mul]]
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    exact (natDegree_add_le _ _).trans (by rw [natDegree_X, natDegree_natCast]; decide)
  have hd' : d.natDegree ≤ 0 := by
    rw [show d = C (1/2 : ℚ) by
      calc
        _ = C (1/2 : ℚ) * (2*d) := by rw [← mul_assoc, hhalf, one_mul]
        _ = _ := by rw [hd, mul_one]]
    simp
  have hε' : ε.natDegree ≤ 0 := by rw [hε]; split <;> simp
  refine reduced_minor ((centeredMatrix r q m n c d ε).submatrix id a.succAbove) hN hn
    (entry_degree c d ε a hc' hd' hε' hq hm ha) (commonOrder r q)
    (fun M ↦ residualOrder r q M a.val (q*m-M)) ?_ ?_
  · intro M hM
    have h : 2*M/q < r := by rcases hq with rfl | rfl <;> norm_num at hm hM ⊢ <;> omega
    have hcut := cutoff_le_baseline h
    have he : r - 1 - 4/q*M = cutoff r q M - r := by
      unfold cutoff
      rcases hq with rfl | rfl <;> norm_num <;> omega
    unfold commonOrder
    rw [he, Nat.sub_add_cancel (le_trans (Nat.sub_le _ _) hcut)]
  · intro M hM
    have aux (j : ℕ) (hj : 1 ≤ j) (hL : j ≤ q*m) :
        rowFactor (q*m) (q*m-j) ^ (commonOrder r q (q*m-j) +
          residualOrder r q (q*m-j) a.val j) ∣
          ((centeredMatrix r q m n c d ε).submatrix id a.succAbove).det := by
      let t := q*m-j
      have ht : t < q*m := by unfold t; omega
      have hf : rowFactor (q*m) t = X + (j : ℚ[X]) := by
        simp [rowFactor, t, Nat.sub_sub_self hL]
      have hcenter : 2*c = rowFactor (q*m) t + (t : ℚ[X]) := by
        rw [hf, hc, add_assoc, ← Nat.cast_add, show j + t = q*m by unfold t; omega]
      have hdvd := centered_cofactor_dvd (rowFactor (q*m) t) c ε d (x t) (y t) a
        hr hn ha hq hm hj hL (by omega) hd hε hcenter (hu t ht) (hx t ht) (hy t ht)
        (hgen t ht) (σ t) (hsx t ht) (hsy t ht) (T t) (hT t ht)
      have hrow : rowFactor (q*m) t - (j : ℚ[X]) = X := by rw [hf, add_sub_cancel_right]
      simpa only [centeredMatrix, cofactorColumn, hrow, Nat.cast_zero, sub_zero] using hdvd
    have h := aux (q*m-M) (by omega) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hM.le] at h
    exact h

/-- Signed maximal minor for column `a`. -/
def signedMinor {O : Type*} [CommRing O] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) O) (a : Fin (n+1)) : O :=
  (-1)^a.val * (A.submatrix id a.succAbove).det

/-- Laplace expansion along a repeated row. This identity does not
assume the maximal minors are nonzero. -/
theorem signedMinor_kernel {O : Type*} [CommRing O] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) O) :
    (∑ b, signedMinor A b • (fun i ↦ A i b)) = (0 : Fin n → O) := by
  ext i
  rw [Finset.sum_apply, Pi.zero_apply]
  let B : Matrix (Fin (n+1)) (Fin (n+1)) O :=
    Matrix.of fun k j ↦ Fin.cases (A i j) (fun l ↦ A l j) k
  have h := Matrix.det_zero_of_row_eq (M := B) (Fin.succ_ne_zero i) (by ext j; simp [B])
  rw [Matrix.det_succ_row_zero] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro b _
  have hb : B.submatrix Fin.succ b.succAbove = A.submatrix id b.succAbove := by
    ext k j
    simp [B]
  rw [hb, Pi.smul_apply, smul_eq_mul, signedMinor, mul_right_comm]
  simp [B]

/-- The signed minors give a polynomial identity among the actual
centered columns. The local cyclic presentation is only needed for
the estimates on the coefficients. -/
theorem centered_kernel {r q m n : ℕ} (c d ε : ℚ[X])
    (hq : q = 1 ∨ q = 2) (hm : m = if q = 1 then (r+1)/2 else r/2)
    (hN : n = r*(q*m)/2 + 1) (hd : 2*d = 1) (hε : ε = if q = 1 then 1 else -1) :
    let A := centeredMatrix r q m n c d ε
    (∑ b, signedMinor A b • cofactorColumn X (2*c) ε d r q m 0 (powers c d r q) b) = 0 := by
  intro A
  have hk := congrArg (evenPolynomial c n) (signedMinor_kernel A)
  rw [map_sum, map_zero] at hk
  refine Eq.trans ?_ hk
  apply sum_congr rfl
  intro b _
  rw [map_smul]
  exact congrArg (signedMinor A b • ·) (evenPolynomial_coordinates c n _
    (cofactorColumn_degree (j := 0) X c d ε hq hm (by omega) b)
    (cofactorColumn_invariant X c d ε hq hm hd hε b)).symm

end
end BinomialPowerSums.Cofactor
