import BinomialPowerSums.SummationCertificates
import Mathlib.Algebra.Polynomial.Bivariate

/-! # Bidegrees and scalar factors of the binomial certificates

The numerator obtained by clearing the entire pole block is a polynomial
in both variables. We prove this by specializing at any putative pole in
the row parameter, without dividing by that specialization. Swapping
variables then computes the two highest possible row coefficients. The
spectral root at one causes a drop of exactly one precisely for the
ordinary family with exponent divisible by six.

The scalar divisibility theorem works over the row ring itself. For a
primitive recurrence it bounds every row-only factor of the numerator
by the full rising product. In the nonresonant case it also computes
the content in terms of the weighted recurrence coefficients.
-/

/-! ## A polynomial model of the row equation

The inner variable is the binomial row `n`, the outer variable is the
summation index `k`. At each of the first `L + 1` integer samples in `k`
we keep track of a whole product of linear factors in `n`. This will
allow us to remove the auxiliary common denominator of the coefficients.
-/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset
noncomputable section

/-- The powers of the first `j` rising factors of the row parameter. -/
def risingRows (r j : ℕ) : ℚ[X] :=
  ∏ h ∈ range j, (X + ((h+1:ℕ) : ℚ[X])) ^ r

/-- The tail of the denominator after the first `j` lines are removed. -/
def rowTail (r j L : ℕ) : ℚ[X][X] :=
  ∏ h ∈ range (L-j), (C (X + ((j+h+1:ℕ) : ℚ[X])) - X) ^ r

/-- The right side of the polynomial certificate equation before passing
to the fraction field of the row ring. -/
def rowTarget {m : ℕ} (r q : ℕ) (p : Fin (m+1) → ℚ[X]) : ℚ[X][X] :=
  ∑ i, C (p i * risingRows r (q*i.val)) * rowTail r (q*i.val) (q*m)

/-- The polynomial equation with a possible scalar multiplier `d(n)`.
The polynomial `B` represents `d(n) A(n,k)`. -/
def RowIdentity {m : ℕ} (ε : ℚ) (r q : ℕ) (p : Fin (m+1) → ℚ[X])
    (d : ℚ[X]) (B : ℚ[X][X]) : Prop :=
  C (C ε) * (C (X + ((q*m : ℕ) : ℚ[X])) - X)^r * taylor 1 B - (X+1)^r * B =
    C d * ((X+1)^r * rowTarget r q p)

theorem rowTarget_map {m : ℕ} (r q : ℕ) (p : Fin (m+1) → ℚ[X]) :
    (rowTarget r q p).map parameter =
      clearedTarget r q (fun i => parameter (p i)) := by
  simp [rowTarget, risingRows, rowTail, clearedTarget, rowNumerator, tailBlock, line,
    Polynomial.map_sum, Polynomial.map_prod, RatFunc.algebraMap_X]

theorem risingRows_mono {j L : ℕ} (r : ℕ) (hj : j ≤ L) :
    risingRows r j ∣ risingRows r L :=
  prod_dvd_prod_of_subset _ _ _ (range_mono hj)

private theorem risingRows_succ (r j : ℕ) :
    risingRows r (j+1) = risingRows r j * (X + ((j+1 : ℕ) : ℚ[X]))^r := by
  rw [risingRows, prod_range_succ, risingRows]

private theorem sample_term (r j L k : ℕ) :
    risingRows r (L-k) ∣ risingRows r j * (rowTail r j L).eval (k:ℚ[X]) := by
  by_cases hj : L-k ≤ j
  · exact (risingRows_mono _ hj).trans (dvd_mul_right ..)
  have hL : L-k = j + (L-k-j) := by omega
  rw [hL, risingRows, prod_range_add, risingRows]
  apply mul_dvd_mul_left
  simp only [rowTail, eval_prod, eval_pow, eval_sub, eval_C, eval_X]
  rw [show L-j = k + (L-k-j) by omega, prod_range_add]
  apply dvd_mul_of_dvd_right
  apply dvd_of_eq
  apply prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

theorem rowTarget_sample {m : ℕ} (r q k : ℕ) (p : Fin (m+1) → ℚ[X]) :
    risingRows r (q*m-k) ∣ (rowTarget r q p).eval (k : ℚ[X]) := by
  rw [rowTarget, eval_finsetSum]
  apply Finset.dvd_sum
  intro i _
  rw [eval_mul, eval_C, mul_assoc]
  exact dvd_mul_of_dvd_right (sample_term ..) _

/-- For `k ≤ L` the sample of any cleared solution with zero constant
term has the full scalar divisor, including when `n + L - k` vanishes.
The extra rising factors allow cancellation at each induction step. -/
theorem RowIdentity.sample {m r q : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {d : ℚ[X]} {B : ℚ[X][X]} (he : RowIdentity ε r q p d B)
    (hε : ε ≠ 0) (hB : B.eval 0 = 0) (k : ℕ) (hk : k ≤ q*m) :
    d * risingRows r (q*m-k) ∣ B.eval (k : ℚ[X]) := by
  induction k with
  | zero => simp [hB]
  | succ k ih =>
    have hs := rowTarget_sample r q k p
    have h := congrArg (eval (k:ℚ[X])) (show _ = _ from he)
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, taylor_eval, eval_add, eval_one] at h
    have hx : X + ((q*m:ℕ) : ℚ[X]) - (k:ℚ[X]) = X + ((q*m-k:ℕ) : ℚ[X]) := by
      rw [Nat.cast_sub (show k ≤ q*m by omega)]
      ring
    rw [hx] at h
    have hw := dvd_add (ih (by omega)) (mul_dvd_mul_left d hs)
    have hh : d * risingRows r (q*m-k) ∣
        C ε * (X + ((q*m-k:ℕ) : ℚ[X])) ^ r * B.eval ((k:ℚ[X])+1) := by
      rw [show C ε * (X + ((q*m-k:ℕ) : ℚ[X])) ^ r * B.eval ((k:ℚ[X])+1) =
        ((k:ℚ[X])+1)^r * (B.eval (k:ℚ[X]) + d * (rowTarget r q p).eval (k:ℚ[X])) by
          linear_combination h]
      exact dvd_mul_of_dvd_right hw _
    let t := q*m-(k+1)
    have hkt : q*m-k = t+1 := by dsimp [t]; omega
    have hn : (X + ((t+1:ℕ) : ℚ[X]))^r ≠ 0 :=
      pow_ne_zero _ (by simpa using (X_add_C_ne_zero ((t+1:ℕ):ℚ)))
    rw [hkt, risingRows_succ, ← mul_assoc, mul_comm (C ε), mul_assoc _ (C ε), mul_comm
      (d * risingRows r t)] at hh
    rw [Nat.cast_succ]
    exact (isUnit_C.mpr hε.isUnit).dvd_mul_left.mp ((mul_dvd_mul_iff_left hn).mp hh)

end
end BinomialPowerSums.RationalCertificate

/-! ## Removal of the row denominators

Specialize a cleared numerator at a root of its auxiliary denominator.
If the specialization is nonzero, its first nonzero integer sample must
come strictly after the largest shift `L`. The homogeneous equation then
forces `L + 1` distinct zeros of multiplicity `r`, contradicting the
degree in the summation index.
-/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset
noncomputable section

private theorem homogeneous_zero {E : Type*} [Field E] [CharZero E]
    {r L : ℕ} {c x : E} {H : E[X]} (hc : c ≠ 0)
    (he : C c * (C x-X)^r * taylor 1 H = (X+1)^r * H)
    (hs : ∀ k : ℕ, k ≤ L → H.eval (k:E) = 0)
    (hd : H.natDegree < r * (L+1)) : H = 0 := by
  by_contra hH
  have hm : ∃ M : ℕ, L ≤ M ∧ x = M := by
    by_contra! hm
    have hz (k : ℕ) : H.eval (k:E) = 0 := by
      induction k with
      | zero => exact hs _ (Nat.zero_le _)
      | succ k ih =>
        by_cases hk : k < L
        · exact hs _ hk
        have h := congrArg (eval (k:E)) he
        simp only [eval_mul, eval_pow, eval_C, eval_sub, eval_X, taylor_eval, ih, mul_zero] at h
        rw [Nat.cast_succ]
        exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc
          (pow_ne_zero _ (sub_ne_zero.mpr (hm k (by omega)))))
    exact (Set.infinite_range_of_injective (Nat.cast_injective (R:=E)))
      ((Polynomial.finite_setOfPred_isRoot hH).subset (Set.range_subset_iff.mpr hz))
  obtain ⟨M,hM,rfl⟩ := hm
  have step (a : E) (ha : a ≠ M) (h : (X-C a)^r ∣ (X+1)^r * H) :
      (X-C (a+1))^r ∣ H := by
    have sep : IsCoprime (X-C a) (C (M:E)-X) := by
      rw [show C (M:E)-X = -(X-C (M:E)) by ring]
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ha).isUnit).neg_right
    have sep' : IsCoprime ((X-C a)^r) (C c * (C (M:E)-X)^r) :=
      (isCoprime_mul_unit_left_right (isUnit_C.mpr hc.isUnit) _ _).mpr sep.pow
    rw [← he] at h
    obtain ⟨W,hW⟩ := sep'.dvd_of_dvd_mul_left h
    refine ⟨taylor (-1) W, ?_⟩
    have h' := congrArg (taylor (-1)) hW
    rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow,
      map_sub, taylor_X, taylor_C, map_neg, map_one] at h'
    rw [h', map_add, map_one]
    ring
  have ht (k : ℕ) (hk : k ≤ L) : (X-C (k:E))^r ∣ H := by
    induction k with
    | zero =>
      have h : (-1:E) ≠ M := by
        intro hh
        have h' : ((M+1 : ℕ):E) = 0 := by rw [Nat.cast_succ, ← hh, neg_add_cancel]
        exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) h'
      simpa using step (-1) h (by simp)
    | succ k ih =>
      rw [Nat.cast_succ]
      exact step k (Nat.cast_injective.ne (show k ≠ M by omega))
        (dvd_mul_of_dvd_right (ih (by omega)) _)
  have hprod : (∏ k ∈ range (L+1), (X-C (k:E))^r) ∣ H := by
    apply prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (pairwise_coprime_X_sub_C (Nat.cast_injective (R:=E)) hij).pow
    · exact fun k hk => ht k (Nat.le_of_lt_succ (mem_range.mp hk))
  have hd' := natDegree_le_of_dvd hprod hH
  rw [natDegree_prod_of_monic _ _ (fun k _ => (monic_X_sub_C _).pow _)] at hd'
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, card_range,
    smul_eq_mul] at hd'
  exact hd.not_ge ((Nat.mul_comm ..).le.trans hd')

private theorem RowIdentity.cancel_prime {m r q : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {d s : ℚ[X]} {B : ℚ[X][X]} (he : RowIdentity ε r q p d B)
    (hε : ε ≠ 0) (hB : B.eval 0 = 0) (hdeg : B.natDegree < r * (q*m+1))
    (hs : Irreducible s) (hsd : s ∣ d) : C s ∣ B := by
  let : Fact (Irreducible s) := ⟨hs⟩
  let E := AdjoinRoot s
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let f : ℚ[X] →+* E := AdjoinRoot.mk s
  have hf : f d = 0 := AdjoinRoot.mk_eq_zero.mpr hsd
  have hu : f (C ε) ≠ 0 := ((isUnit_C.mpr hε.isUnit).map f).ne_zero
  have eqn := congrArg (Polynomial.map f) (show _ = _ from he)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_taylor, map_one,
    hf, map_zero, zero_mul, sub_eq_zero] at eqn
  have sample (k : ℕ) (hk : k ≤ q*m) : (B.map f).eval (k:E) = 0 := by
    have hd := (dvd_mul_right d _).trans (he.sample hε hB k hk)
    rw [← map_natCast f k, eval_map_apply]
    exact AdjoinRoot.mk_eq_zero.mpr (hsd.trans hd)
  have hz := homogeneous_zero hu eqn sample (natDegree_map_le.trans_lt hdeg)
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply AdjoinRoot.mk_eq_zero.mp
  change f (B.coeff i) = 0
  rw [← coeff_map, hz, coeff_zero]

private theorem clear_row_coefficients (A : K[X]) :
    ∃ (d : ℚ[X]) (B : ℚ[X][X]), d ≠ 0 ∧ B.map parameter = C (parameter d) * A := by
  induction A using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    obtain ⟨d,B,hd,hB⟩ := ihP
    obtain ⟨e,W,he,hW⟩ := ihQ
    refine ⟨d*e, C e * B + C d * W, mul_ne_zero hd he, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, hB, hW, map_mul, map_mul]
    ring
  | monomial i a =>
    refine ⟨a.denom, monomial i a.num, a.denom_ne_zero, ?_⟩
    have hn := (div_eq_iff ((map_ne_zero_iff parameter
      (RatFunc.algebraMap_injective ℚ)).mpr a.denom_ne_zero)).mp a.num_div_denom
    change parameter a.num = a * parameter a.denom at hn
    rw [Polynomial.map_monomial, hn, ← C_mul_X_pow_eq_monomial,
      ← C_mul_X_pow_eq_monomial, map_mul]
    ring

private theorem lift_row_equation {m r q : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {A : K[X]} {d : ℚ[X]} {B : ℚ[X][X]}
    (he : C (RatFunc.C ε) * line (q*m)^r * taylor 1 A - (X+1)^r * A =
      (X+1)^r * clearedTarget r q (fun i => parameter (p i)))
    (hB : B.map parameter = C (parameter d) * A) :
    RowIdentity ε r q p d B := by
  unfold RowIdentity
  apply Polynomial.map_injective parameter (RatFunc.algebraMap_injective ℚ)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_taylor, map_one,
    map_add, map_natCast, RatFunc.algebraMap_X, RatFunc.algebraMap_C, hB, taylor_mul,
    taylor_C, rowTarget_map]
  rw [Polynomial.map_natCast]
  unfold line row at he
  rw [map_add, map_natCast] at he
  linear_combination C (parameter d) * he

/-- A numerator of summation degree strictly below `r(L+1)`, vanishing
at zero, has polynomial dependence on the row parameter. -/
theorem polynomial_row_lift {m r q : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {A : K[X]} (hε : ε ≠ 0)
    (he : C (RatFunc.C ε) * line (q*m)^r * taylor 1 A - (X+1)^r * A =
      (X+1)^r * clearedTarget r q (fun i => parameter (p i)))
    (ha : A.eval 0 = 0) (hdeg : A.natDegree < r * (q*m+1)) :
    ∃ B : ℚ[X][X], B.map parameter = A ∧ RowIdentity ε r q p 1 B := by
  obtain ⟨d,B,hd,hB⟩ := clear_row_coefficients A
  have elim (d : ℚ[X]) (hd : d ≠ 0) (B : ℚ[X][X])
      (hB : B.map parameter = C (parameter d) * A) : ∃ V : ℚ[X][X], V.map parameter = A := by
    induction d using WfDvdMonoid.induction_on_irreducible generalizing B with
    | zero => exact (hd rfl).elim
    | unit d hu =>
      obtain ⟨u,hu⟩ := hu.exists_left_inv
      refine ⟨C u * B, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_C, hB, ← mul_assoc, ← map_mul, ← map_mul, hu,
        map_one, map_one, one_mul]
    | mul d s hd' hs ih =>
      have hzero : B.eval 0 = 0 := by
        apply RatFunc.algebraMap_injective ℚ
        rw [← eval_map_apply, hB]
        simp [ha]
      have hdeg' : B.natDegree < r * (q*m+1) := by
        rw [← natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ) B, hB]
        exact (natDegree_C_mul_le ..).trans_lt hdeg
      obtain ⟨W,hW⟩ := (lift_row_equation he hB).cancel_prime hε hzero hdeg' hs
        (dvd_mul_right ..)
      apply ih hd' W
      apply mul_left_cancel₀ (C_ne_zero.mpr
        ((map_ne_zero_iff parameter (RatFunc.algebraMap_injective ℚ)).mpr hs.ne_zero))
      rw [hW, Polynomial.map_mul, Polynomial.map_C, map_mul, map_mul, mul_assoc] at hB
      exact hB
  obtain ⟨V,hV⟩ := elim d hd B hB
  exact ⟨V, hV, lift_row_equation he (by simp [hV])⟩

end
end BinomialPowerSums.RationalCertificate

/-! ## Support of the row factors of the numerator

We use the distinct `k`-degrees of the rows over the polynomial ring
`ℚ[n]`. The conclusion retains multiplicities. Even before primitivity,
every row factor of the numerator divides each `pᵢ(n) (n+1)_{qi}^r`.
-/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset Filter
open scoped Classical
noncomputable section

private theorem rowTail_degree (r j L : ℕ) :
    (rowTail r j L).natDegree = r*(L-j) := by
  have hn (x : ℚ[X]) : (C x-X : ℚ[X][X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero]
    exact X_sub_C_ne_zero _
  rw [rowTail, natDegree_prod _ _ (fun i _ => pow_ne_zero _ (hn _))]
  have hd (x : ℚ[X]) : (C x-X : ℚ[X][X]).natDegree = 1 := by
    rw [natDegree_sub, natDegree_X_sub_C]
  simp only [natDegree_pow, hd, mul_one, sum_const, card_range, smul_eq_mul]
  exact Nat.mul_comm ..

private theorem rowTail_unit (r j L : ℕ) : IsUnit (rowTail r j L).leadingCoeff := by
  have h (x : ℚ[X]) : (C x-X : ℚ[X][X]).leadingCoeff = -1 := by
    rw [← neg_sub, leadingCoeff_neg, (monic_X_sub_C _).leadingCoeff]
  rw [rowTail, leadingCoeff_prod]
  simp only [leadingCoeff_pow, h, prod_const]
  exact (isUnit_neg_one.pow _).pow _

private theorem rowTarget_extract {m r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (p : Fin (m+1) → ℚ[X]) {d : ℚ[X]} (h : C d ∣ rowTarget r q p) :
    ∀ i, d ∣ p i * risingRows r (q*i.val) := by
  let W (i : Fin (m+1)) := p i * risingRows r (q*i.val)
  let T (i : Fin (m+1)) := rowTail r (q*i.val) (q*m)
  let S (i : Fin (m+1)) := C (W i) * T i
  have fall {i j : Fin (m+1)} (hij : i < j) : (S j).natDegree < (T i).natDegree := by
    apply (natDegree_C_mul_le ..).trans_lt
    dsimp [T]
    rw [rowTail_degree, rowTail_degree]
    have h₁ := Nat.mul_lt_mul_of_pos_left (show i.val < j.val from hij) hq
    have h₂ := Nat.mul_le_mul_left q (Nat.le_of_lt_succ j.isLt)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hr
  have extract (s : Finset (Fin (m+1))) (hs : C d ∣ ∑ j ∈ s, S j) :
      ∀ j ∈ s, d ∣ W j := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro j hj
      let i := s.min' ⟨j,hj⟩
      have hi : i ∈ s := s.min'_mem _
      have hd := (C_dvd_iff_dvd_coeff ..).mp hs (T i).natDegree
      rw [finsetSum_coeff, sum_eq_single_of_mem i hi] at hd
      · change d ∣ (C (W i) * T i).coeff _ at hd
        rw [coeff_C_mul, coeff_natDegree] at hd
        have hw : d ∣ W i := (rowTail_unit ..).dvd_mul_right.mp hd
        by_cases hji : j = i
        · exact hji.symm ▸ hw
        refine ih (s.erase i) (erase_ssubset hi) ?_ j (mem_erase.mpr ⟨hji,hj⟩)
        rw [sum_erase_eq_sub hi]
        exact dvd_sub hs (dvd_mul_of_dvd_left (C.map_dvd hw) _)
      · intro k hk hki
        exact coeff_eq_zero_of_natDegree_lt (fall (lt_of_le_of_ne (s.min'_le k hk) hki.symm))
  exact fun i => extract univ h i (mem_univ _)

private theorem cancel_outer_shift {Z : ℚ[X][X]} {d : ℚ[X]} {r : ℕ}
    (h : C d ∣ (X+1)^r * Z) : C d ∣ Z := by
  obtain ⟨P,hP⟩ := h
  have he := congrArg (taylor (-1)) hP
  rw [taylor_mul, taylor_pow, map_add, taylor_X, map_neg, map_one, taylor_one, map_one, show (X:ℚ[X][X]) + -1 + 1 = X by ring,
    taylor_mul, taylor_C] at he
  have hd : C d ∣ taylor (-1) Z := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← coeff_mul_X_pow _ r i, mul_comm, he, coeff_C_mul]
    exact dvd_mul_right ..
  obtain ⟨V,hV⟩ := hd
  refine ⟨taylor 1 V, ?_⟩
  have h' := congrArg (taylor 1) hV
  rwa [taylor_taylor, add_neg_cancel, taylor_zero, taylor_mul, taylor_C] at h'

/-- No assumption of primitivity is needed to bound the scalar factors
of the numerator by each row coefficient with its rising factors. -/
theorem RowIdentity.factor_dvd {m r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]}
    (he : RowIdentity ε r q p 1 A) {d : ℚ[X]} (hd : C d ∣ A) :
    ∀ i, d ∣ p i * risingRows r (q*i.val) := by
  apply rowTarget_extract hr hq
  apply cancel_outer_shift (r:=r)
  unfold RowIdentity at he
  rw [map_one, one_mul] at he
  rw [← he]
  obtain ⟨V,rfl⟩ := hd
  rw [taylor_mul, taylor_C]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

/-- For a primitive recurrence every factor of the numerator that is
independent of `k` divides `∏_{j=1}^L (n+j)^r`. In particular its only
possible roots are `-1,…,-L`, each with multiplicity at most `r`. -/
theorem RowIdentity.primitive_factor_dvd {m r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]}
    (he : RowIdentity ε r q p 1 A) (hp : univ.gcd p = 1)
    {d : ℚ[X]} (hd : C d ∣ A) : d ∣ risingRows r (q*m) := by
  have h : d ∣ univ.gcd (fun i => p i * risingRows r (q*m)) := by
    apply Finset.dvd_gcd
    intro i _
    have hi := Nat.mul_le_mul_left q (Nat.le_of_lt_succ i.isLt)
    exact (he.factor_dvd hr hq hd i).trans (mul_dvd_mul_left _ (risingRows_mono _ hi))
  rw [Finset.gcd_mul_right, hp, one_mul, dvd_normalize_iff] at h
  exact h

/-- A bivariate numerator over `ℚ[n,k]`, normalized by the full pole block.
The polynomial identity records the equation before any specialization. -/
structure PolynomialCertificate {m : ℕ} (ε : ℚ) (r q : ℕ)
    (p : Fin (m+1) → ℚ[X]) (A : ℚ[X][X]) : Prop where
  equation : RowIdentity ε r q p 1 A
  unique : ∀ b : F,
    difference (RatFunc.C ε) r b = target r q (fun i => parameter (p i)) ↔
      b = emb (A.map parameter) / emb (block r (q*m))
  coprime : IsCoprime (A.map parameter) (block r (q*m))
  origin : X^r ∣ A
  degree : A.natDegree = r * (q*m) + (if RatFunc.C ε * (-1:K)^r = 1 then 1 else 0)

private theorem lift_certificate {m r q : ℕ} (hr : 0 < r)
    {ε : ℚ} (hε : ε ≠ 0) (hr1 : r = 1 → ε = 1)
    (p : Fin (m+1) → ℚ[X]) {b : F} {A : K[X]}
    (hu : ∀ c, difference (RatFunc.C ε) r c = target r q (fun i => parameter (p i)) ↔ c = b)
    (hc : IsCoprime A (block r (q*m))) (hx : X^r ∣ A)
    (hb : b = emb A / emb (block r (q*m)))
    (hd : A.natDegree = r * (q*m) + (if RatFunc.C ε * (-1:K)^r = 1 then 1 else 0)) :
    ∃ V : ℚ[X][X], PolynomialCertificate ε r q p V := by
  have hε' : (RatFunc.C ε : K) ≠ 0 :=
    (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hε
  obtain ⟨W,hW,he⟩ := polynomial_numerator hε' _ ((hu b).mpr rfl)
  have hn := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr (block_ne r (q*m))
  have hw : W = A := by
    apply RatFunc.algebraMap_injective K
    rw [← hW, mul_comm]
    exact (eq_div_iff hn).mp hb
  subst W
  have ha : A.eval 0 = 0 := by
    obtain ⟨V,hV⟩ := hx
    rw [hV]
    simp [hr.ne']
  have hdeg : A.natDegree < r * (q*m+1) := by
    rw [hd, Nat.mul_add, Nat.mul_one]
    by_cases h : r = 1
    · norm_num [h, hr1 h]
    · split <;> omega
  obtain ⟨V,hV,heV⟩ := polynomial_row_lift hε he ha hdeg
  refine ⟨V, heV, ?_, by rw [hV]; exact hc, ?_, ?_⟩
  · intro c
    rw [hu, hb, hV]
  · rw [X_pow_dvd_iff]
    intro i hi
    apply RatFunc.algebraMap_injective ℚ
    change parameter (V.coeff i) = parameter 0
    rw [← coeff_map, map_zero, hV]
    exact X_pow_dvd_iff.mp hx i hi
  · rw [← natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ) V, hV, hd]

/-- Ordinary minimum-width recurrences admit a polynomial numerator in
both variables. Apply `equation.primitive_factor_dvd` to a primitive row. -/
theorem ordinary_polynomial_certificate {r : ℕ} (hr : 0 < r)
    (p : Fin ((r+1)/2+1) → ℚ[X]) (h0 : p 0 ≠ 0) (hl : p (Fin.last ((r+1)/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℚ)*(ordinary r (n+i.val):ℚ) = 0) :
    ∃ A : ℚ[X][X], PolynomialCertificate 1 r 1 p A := by
  obtain ⟨b,hu,_,A,hc,hx,hb,hd⟩ := ordinary_certificate hr p h0 hl h
  apply lift_certificate hr one_ne_zero (fun _ => rfl) p (b:=b) (A:=A)
  · simpa using hu
  · simpa using hc
  · exact hx
  · simpa using hb
  · simpa using hd

/-- The row variable of this certificate is the actual binomial row,
so the alternating recurrence samples it at `2n`. -/
theorem alternating_polynomial_certificate {r : ℕ} (hr : 2 ≤ r)
    (p : Fin (r/2+1) → ℚ[X]) (h0 : p 0 ≠ 0) (hl : p (Fin.last (r/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val*(p i).eval (2*(n:ℚ))*
      (alternating r (n+i.val):ℚ) = 0) :
    ∃ A : ℚ[X][X], PolynomialCertificate (-1) r 2 p A := by
  obtain ⟨b,hu,_,A,hc,hx,hb,hd⟩ := alternating_certificate hr p h0 hl h
  exact lift_certificate (by omega) (by norm_num) (by omega) p (b:=b) (A:=A)
    (by simpa using hu) hc hx hb (by simpa using hd)

end
end BinomialPowerSums.RationalCertificate

/-! ## The degree of the numerator in the row variable -/
namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset Polynomial.Bivariate
noncomputable section

private abbrev tshift := (taylorEquiv (1:ℚ)).toRingEquiv.toRingHom

private theorem swap_shift (A : ℚ[X][X]) :
    swap (taylor 1 A) = (swap A).map tshift := by
  induction A using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, map_add, Polynomial.map_add, hP, hQ]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, taylor_mul, taylor_C, taylor_pow, taylor_X,
      map_one, map_mul, map_pow, map_add, map_one, swap_C, swap_Y, map_mul, map_pow,
      swap_C, swap_Y, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_map]
    have hh : tshift.comp C = (C : ℚ →+* ℚ[X]) := by
      apply RingHom.ext
      intro c
      exact taylor_C ..
    rw [hh, show tshift X = X+1 by change taylor (1:ℚ) X = _; rw [taylor_X, map_one], map_add,
      map_one]

private theorem swap_degree_relation {m r q : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {A : ℚ[X][X]} (hε : ε ≠ 0) (hr : 0 < r) (ha : A ≠ 0)
    (he : RowIdentity ε r q p 1 A) :
    (swap (rowTarget r q p)).natDegree = r + (swap A).natDegree := by
  have hA : swap A ≠ 0 := (map_ne_zero_iff swap swap.injective).mpr ha
  have hsh : Function.Injective tshift := (taylorEquiv (1:ℚ)).injective
  have hV : (swap A).map tshift ≠ 0 := by
    rw [← Polynomial.map_zero tshift]
    exact (Polynomial.map_injective tshift hsh).ne hA
  let N := (q*m : ℕ)
  let G := X + C ((N:ℚ[X])-X)
  have hg : G ≠ 0 := X_add_C_ne_zero _
  have hs := congrArg swap (show _ = _ from he)
  simp only [map_mul, map_sub, map_pow, map_add, map_one, one_mul, swap_C_C, swap_Y,
    swap_shift, swap_X, map_natCast] at hs
  have hw : (X:ℚ[X][X]) + (N:ℚ[X][X]) - C X = G := by
    simp only [G, map_sub, map_natCast, add_sub_assoc]
  have hu : (C (C ε) : ℚ[X][X]) ≠ 0 := C_ne_zero.mpr (C_ne_zero.mpr hε)
  have hv : (X+1:ℚ[X])^r ≠ 0 := pow_ne_zero _
    (by simpa using X_add_C_ne_zero (1:ℚ))
  have hc : (C (X:ℚ[X]) + 1)^r = C ((X+1:ℚ[X])^r) := by simp
  rw [hw, hc] at hs
  have hd₁ : (C (C ε) * G^r * (swap A).map tshift).natDegree = r + (swap A).natDegree := by
    rw [natDegree_mul (mul_ne_zero hu (pow_ne_zero _ hg)) hV, natDegree_C_mul
      (C_ne_zero.mpr hε), natDegree_pow, natDegree_map_eq_of_injective hsh]
    rw [show G.natDegree = 1 from natDegree_X_add_C _, mul_one]
  have hd₂ : (C ((X+1:ℚ[X])^r) * swap A).natDegree = (swap A).natDegree :=
    natDegree_C_mul hv
  have hlt : (C ((X+1:ℚ[X])^r) * swap A).natDegree <
      (C (C ε) * G^r * (swap A).map tshift).natDegree := by rw [hd₂, hd₁]; omega
  have hdeg := congrArg natDegree hs.symm
  rw [natDegree_C_mul hv, natDegree_sub_eq_left_of_natDegree_lt hlt, hd₁] at hdeg
  exact hdeg

private def swappedWeight (r j L : ℕ) : ℚ[X][X] := swap (C (risingRows r j) * rowTail r j L)

private theorem swappedWeight_spec (r j L : ℕ) (hj : j ≤ L) :
    (swappedWeight r j L).Monic ∧ (swappedWeight r j L).natDegree = r*L := by
  let u (h : ℕ) : ℚ[X][X] := (X + C (((h+1):ℕ) : ℚ[X])) ^ r
  let v (h : ℕ) : ℚ[X][X] := (X + C ((((j+h+1):ℕ):ℚ[X])-X)) ^ r
  have hu (h : ℕ) : (u h).Monic := (monic_X_add_C _).pow _
  have hv (h : ℕ) : (v h).Monic := (monic_X_add_C _).pow _
  have hw : swappedWeight r j L = (∏ h ∈ range j, u h) * ∏ h ∈ range (L-j), v h := by
    simp only [swappedWeight, risingRows, rowTail, map_mul, map_prod, map_pow, map_add,
      map_natCast, map_sub, swap_X, swap_Y, u, v, add_sub_assoc]
  rw [hw]
  have hm := monic_prod_of_monic (range j) u (fun h _ => hu h)
  have hn := monic_prod_of_monic (range (L-j)) v (fun h _ => hv h)
  refine ⟨hm.mul hn, ?_⟩
  rw [natDegree_mul hm.ne_zero hn.ne_zero, natDegree_prod_of_monic _ _ (fun h _ => hu h),
    natDegree_prod_of_monic _ _ (fun h _ => hv h)]
  simp only [u, v, natDegree_pow, natDegree_X_add_C, mul_one, sum_const, card_range, smul_eq_mul]
  rw [← add_mul, Nat.add_sub_of_le hj, Nat.mul_comm]

private theorem swap_target {m r q D : ℕ} {p : Fin (m+1) → ℚ[X]}
    (hd : ∀ i, (p i).natDegree ≤ D) :
    (swap (rowTarget r q p)).natDegree ≤ D + r*(q*m) ∧
    (swap (rowTarget r q p)).coeff (D + r*(q*m)) = C (∑ i, (p i).coeff D) := by
  let w i := swappedWeight r (q*(i:Fin (m+1)).val) (q*m)
  have hw (i) : (w i).Monic ∧ (w i).natDegree = r*(q*m) :=
    swappedWeight_spec _ _ _ (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt))
  have h : swap (rowTarget r q p) = ∑ i, (p i).map C * w i := by
    rw [rowTarget, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w, swappedWeight]
    rw [map_mul C, mul_assoc, map_mul, swap_C]
  have hp (i) : ((p i).map (C : ℚ →+* ℚ[X])).natDegree ≤ D :=
    natDegree_map_le.trans (hd i)
  rw [h]
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      natDegree_mul_le.trans (Nat.add_le_add (hp i) (hw i).2.le))
  · rw [finsetSum_coeff, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_mul_add_eq_of_natDegree_le (hp i) (hw i).2.le, ← (hw i).2,
      coeff_natDegree, (hw i).1.leadingCoeff, mul_one, coeff_map]

/-- The maximal possible degree in the row parameter and the exact
criterion for attaining it, directly in terms of the leading column. -/
theorem RowIdentity.row_degree {m r q D : ℕ} {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]}
    (he : RowIdentity ε r q p 1 A) (hε : ε ≠ 0) (hr : 0 < r) (ha : A ≠ 0)
    (hd : ∀ i, (p i).natDegree ≤ D) :
    r + (swap A).natDegree ≤ D + r*(q*m) ∧
    (r + (swap A).natDegree = D + r*(q*m) ↔ ∑ i, (p i).coeff D ≠ 0) := by
  rw [← swap_degree_relation hε hr ha he]
  obtain ⟨h₁,h₂⟩ := swap_target (r:=r) (q:=q) hd
  refine ⟨h₁, ⟨?_, ?_⟩⟩
  · intro ht
    rw [← ht, coeff_natDegree] at h₂
    intro hz
    rw [hz, map_zero, leadingCoeff_eq_zero] at h₂
    have hdeg := swap_degree_relation hε hr ha he
    rw [h₂, natDegree_zero] at hdeg
    omega
  · intro hn
    exact natDegree_eq_of_le_of_coeff_ne_zero h₁ (h₂ ▸ C_ne_zero.mpr hn)

end
end BinomialPowerSums.RationalCertificate

/-! ## The resonance term in the degree of the certificate -/
namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset Polynomial.Bivariate
noncomputable section

private theorem swappedWeight_next (r j L : ℕ) :
    (swappedWeight r j L).nextCoeff.coeff 1 = -(r:ℚ) * ((L-j:ℕ) : ℚ) := by
  let u (h : ℕ) : ℚ[X][X] := (X + C (((h+1):ℕ) : ℚ[X])) ^ r
  let v (h : ℕ) : ℚ[X][X] := (X + C ((((j+h+1):ℕ):ℚ[X])-X)) ^ r
  have hu (h : ℕ) : (u h).Monic := (monic_X_add_C _).pow _
  have hv (h : ℕ) : (v h).Monic := (monic_X_add_C _).pow _
  have hw : swappedWeight r j L = (∏ h ∈ range j, u h) * ∏ h ∈ range (L-j), v h := by
    simp only [swappedWeight, risingRows, rowTail, map_mul, map_prod, map_pow, map_add,
      map_natCast, map_sub, swap_X, swap_Y, u, v, add_sub_assoc]
  have acc (W : ℕ → ℚ[X][X]) (hm : ∀ h, (W h).Monic) (a : ℚ)
      (hW : ∀ i, (W i).nextCoeff.coeff 1 = a) (t : ℕ) :
      (∏ i ∈ range t, W i).nextCoeff.coeff 1 = t*a := by
    induction t with
    | zero => simp [nextCoeff]
    | succ k ih =>
      rw [prod_range_succ, (monic_prod_of_monic _ W (fun i _ => hm i)).nextCoeff_mul (hm k),
        coeff_add, ih, hW]
      push_cast
      ring
  have h₀ (i) : (u i).nextCoeff.coeff 1 = 0 := by
    dsimp [u]
    rw [(monic_X_add_C _).nextCoeff_pow, nextCoeff_X_add_C]
    simp
  have h₁ (i) : (v i).nextCoeff.coeff 1 = -(r:ℚ) := by
    dsimp [v]
    rw [(monic_X_add_C _).nextCoeff_pow, nextCoeff_X_add_C]
    simp [coeff_one]
  rw [hw, (monic_prod_of_monic _ u (fun h _ => hu h)).nextCoeff_mul
    (monic_prod_of_monic _ v (fun h _ => hv h)), coeff_add, acc u hu _ h₀, acc v hv _ h₁]
  ring

private theorem next_slope {p : ℚ[X]} {D n : ℕ} (hp : p.natDegree ≤ D)
    (hn : 0 < n) {W : ℚ[X][X]} (hw : W.Monic) (hd : W.natDegree = n) :
    (((p.map C) * W).coeff (D+n-1)).coeff 1 = p.coeff D * W.nextCoeff.coeff 1 := by
  rw [coeff_mul, finsetSum_coeff]
  rw [sum_eq_single_of_mem (D,n-1) (by rw [HasAntidiagonal.mem_antidiagonal]; omega)]
  · rw [coeff_map, coeff_C_mul, nextCoeff_of_natDegree_pos (by omega), hd]
  · rintro ⟨a,b⟩ hab hne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    have hne' : ¬(a = D ∧ b = n-1) := fun he => hne (Prod.ext he.1 he.2)
    simp only [coeff_map, coeff_C_mul]
    by_cases ha : D < a
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt ha), zero_mul]
    by_cases hb : n < b
    · rw [coeff_eq_zero_of_natDegree_lt (show W.natDegree < b by omega), coeff_zero, mul_zero]
    have : b = n := by omega
    rw [this, ← hd, coeff_natDegree, hw.leadingCoeff, coeff_one, if_neg (by decide), mul_zero]

private theorem swap_slope {m r q D : ℕ} {p : Fin (m+1) → ℚ[X]}
    (hn : 0 < r*(q*m)) (hd : ∀ i, (p i).natDegree ≤ D) (hc : ∑ i, (p i).coeff D = 0) :
    ((swap (rowTarget r q p)).coeff (D+r*(q*m)-1)).coeff 1 =
      (r:ℚ)*q * (∑ i, (p i).coeff D * i.val) := by
  let w i := swappedWeight r (q*(i:Fin (m+1)).val) (q*m)
  have hw (i) : (w i).Monic ∧ (w i).natDegree = r*(q*m) :=
    swappedWeight_spec _ _ _ (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt))
  have h : swap (rowTarget r q p) = ∑ i, (p i).map C * w i := by
    rw [rowTarget, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w, swappedWeight]
    rw [map_mul C, mul_assoc, map_mul, swap_C]
  rw [h, finsetSum_coeff, finsetSum_coeff]
  calc
    _ = ∑ i, ((r:ℚ)*q * ((p i).coeff D * i.val) - (r:ℚ)*(q*m) * (p i).coeff D) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [next_slope (hd i) hn (hw i).1 (hw i).2]
      dsimp only [w]
      rw [swappedWeight_next, Nat.cast_sub (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt))]
      push_cast
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hc, mul_zero, sub_zero]

theorem RowIdentity.row_degree_resonant {m r q D : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {A : ℚ[X][X]} (he : RowIdentity ε r q p 1 A) (hε : ε ≠ 0)
    (hr : 0 < r) (hq : 0 < q) (hm : 0 < m) (ha : A ≠ 0)
    (hd : ∀ i, (p i).natDegree ≤ D) (hc : ∑ i, (p i).coeff D = 0)
    (hs : ∑ i, (p i).coeff D * i.val ≠ 0) :
    r + (swap A).natDegree + 1 = D + r*(q*m) := by
  have hn := Nat.mul_pos hr (Nat.mul_pos hq hm)
  have ht := swap_slope hn hd hc
  have hne : (swap (rowTarget r q p)).coeff (D+r*(q*m)-1) ≠ 0 := by
    intro hz
    rw [hz, coeff_zero] at ht
    exact (mul_ne_zero (by positivity : (r:ℚ)*q ≠ 0) hs) ht.symm
  have hlow := le_natDegree_of_ne_zero hne
  rw [swap_degree_relation hε hr ha he] at hlow
  obtain ⟨hu,heq⟩ := he.row_degree hε hr ha hd
  have hlt : r + (swap A).natDegree ≠ D + r*(q*m) := fun h => (heq.mp h) hc
  omega

end
end BinomialPowerSums.RationalCertificate

/-! ## Unit roots of the leading row column -/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Filter Finset Spectra Moment
open scoped Classical
noncomputable section

def rowDegree {m : ℕ} (p : Fin (m+1) → ℚ[X]) := univ.sup (fun i => (p i).natDegree)

theorem ordinary_one_iff {r : ℕ} (hr : 0 < r) :
    (∃ k : Fin ((r+1)/2), ordinaryValue r k = 1) ↔ 6 ∣ r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  constructor
  · rintro ⟨k,hk⟩
    rw [ordinaryValue_eq] at hk
    let a := Real.pi * k.val / r
    have ha : 0 ≤ a := div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) hr'.le
    have hb : a < Real.pi/2 := by
      have ht : 2 * (k.val:ℝ) < r := by exact_mod_cast (show 2 * k.val < r by omega)
      rw [show a = _ from rfl, div_lt_iff₀ hr']
      nlinarith [mul_lt_mul_of_pos_left ht Real.pi_pos]
    have hc : 0 < 2 * Real.cos a := mul_pos (by norm_num)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb⟩)
    have he : 2 * Real.cos a = 1 := by
      apply (pow_eq_one_iff_of_nonneg hc.le hr.ne').mp
      change (-1:ℝ)^k.val * (2*Real.cos a)^r = 1 at hk
      simpa [abs_mul, abs_pow, abs_of_pos hc] using congrArg abs hk
    have hsign : (-1:ℝ)^k.val = 1 := by
      change (-1:ℝ)^k.val * (2*Real.cos a)^r = 1 at hk
      simpa [he] using hk
    have hev : k.val % 2 = 0 := by
      rw [neg_one_pow_eq_pow_mod_two] at hsign
      by_contra hh
      rw [show k.val % 2 = 1 by omega, pow_one] at hsign
      norm_num at hsign
    have heq : a = Real.pi / 3 := by
      rcases lt_trichotomy a (Real.pi/3) with h | h | h
      · have ht := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two ha
          (show Real.pi/3 ≤ Real.pi/2 by linarith [Real.pi_pos]) h
        linarith [Real.cos_pi_div_three]
      · exact h
      · have ht := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
          (show 0 ≤ Real.pi/3 by linarith [Real.pi_pos]) hb.le h
        linarith [Real.cos_pi_div_three]
    have hmul : 3 * k.val = r := by
      have ht : (3:ℝ) * k.val = r := by
        apply mul_left_cancel₀ Real.pi_pos.ne'
        dsimp [a] at heq
        linear_combination 3 * (div_eq_iff hr'.ne').mp heq
      exact_mod_cast ht
    omega
  · rintro ⟨a,ha⟩
    refine ⟨⟨2*a,by omega⟩, ?_⟩
    rw [ordinaryValue_eq]
    have hx : Real.pi * ((2*a:ℕ):ℝ) / r = Real.pi / 3 := by
      rw [div_eq_iff hr'.ne',ha]
      push_cast
      ring
    simp only [pow_mul, hx, Real.cos_pi_div_three]
    norm_num

theorem ordinary_top {r : ℕ} (hr : 0 < r) (p : Fin ((r+1)/2+1) → ℚ[X])
    (h0 : p 0 ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℚ)*(ordinary r (n+i.val):ℚ) = 0) :
    ((∑ i, (p i).coeff (rowDegree p)) = 0 ↔ 6 ∣ r) ∧
    (6 ∣ r → ∑ i, (p i).coeff (rowDegree p) * i.val ≠ 0) := by
  let P i := (p i).map (Rat.castHom ℂ)
  have hh : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℂ)*(ordinary r (n+i.val):ℂ)=0 := by
    filter_upwards [h] with n hn
    have h' := congrArg (Rat.castHom ℂ) hn
    simpa only [map_sum,map_mul,map_zero,map_natCast,← eval_map_apply,P] using h'
  obtain ⟨c,hc,he⟩ := ordinary_minimal_characteristic hr P ⟨0,Polynomial.map_ne_zero h0⟩ hh
  have hd : OreSymbol.maxDegree P = rowDegree p := by simp [OreSymbol.maxDegree, rowDegree, P]
  rw [hd] at he
  let χ := leadingColumn P (rowDegree p)
  have hv : χ.eval 1 = ((∑ i, (p i).coeff (rowDegree p) : ℚ) : ℂ) := by
    simp [χ, leadingColumn, P, eval_finsetSum]
  have hdv : (derivative χ).eval 1 = ((∑ i, (p i).coeff (rowDegree p) * i.val : ℚ) : ℂ) := by
    simp [χ, leadingColumn, P, eval_finsetSum, derivative_X_pow]
  constructor
  · rw [← Rat.cast_eq_zero (α:=ℂ), ← hv, ← ordinary_one_iff hr]
    dsimp only [χ]
    rw [he, eval_mul, eval_C, eval_prod, mul_eq_zero, or_iff_right hc, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨k,_,hk⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
      exact ⟨k, by exact_mod_cast hk.symm⟩
    · rintro ⟨k,hk⟩
      exact ⟨k, mem_univ _, by simp [hk]⟩
  · intro h6
    obtain ⟨k,hk⟩ := (ordinary_one_iff hr).mpr h6
    intro hz
    rw [hz, Rat.cast_zero] at hdv
    dsimp only [χ] at hdv
    rw [he, derivative_C_mul, eval_mul, eval_C, derivative_prod_finset, eval_finsetSum,
      sum_eq_single_of_mem k (mem_univ _)] at hdv
    · rw [eval_mul, derivative_X_sub_C, eval_one, mul_one, eval_prod] at hdv
      apply (mul_ne_zero hc _ hdv)
      apply prod_ne_zero_iff.mpr
      intro i hi
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro hki
      apply (mem_erase.mp hi).1
      apply ordinary_injective r
      change ordinaryValue r i = ordinaryValue r k
      rw [hk]
      exact_mod_cast hki.symm
    · intro i _ hi
      rw [eval_mul, eval_prod]
      apply mul_eq_zero_of_left
      apply Finset.prod_eq_zero (mem_erase.mpr ⟨hi.symm, mem_univ _⟩)
      simp [hk]

end
end BinomialPowerSums.RationalCertificate

namespace BinomialPowerSums.RationalCertificate
open Polynomial Filter Finset Spectra Moment
open scoped Classical
noncomputable section

private theorem scale_coeff (p : ℚ[X]) (d : ℕ) :
    (p.comp (C 2 * X)).coeff d = p.coeff d * 2^d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
      ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

theorem alternating_top {r : ℕ} (hr : 2 ≤ r) (p : Fin (r/2+1) → ℚ[X]) (h0 : p 0 ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val*(p i).eval (2*(n:ℚ))*
      (alternating r (n+i.val):ℚ) = 0) :
    ∑ i, (p i).coeff (rowDegree p) ≠ 0 := by
  let P i := (C ((-1:ℚ)^i.val)*(p i).comp (C 2*X)).map (Rat.castHom ℂ)
  have hp : P 0 ≠ 0 := by
    simp only [P,Fin.val_zero,pow_zero,map_one,one_mul,ne_eq,Polynomial.map_eq_zero]
    intro hz
    apply h0
    ext n
    have hv := scale_coeff (p 0) n
    rw [hz, coeff_zero] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_right (by positivity)
  have hh : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℂ)*(alternating r (n+i.val):ℂ)=0 := by
    filter_upwards [h] with n hn
    have ev i : (P i).eval (n:ℂ) = Rat.castHom ℂ ((-1:ℚ)^i.val * (p i).eval (2*(n:ℚ))) := by
      change ((C ((-1:ℚ)^i.val)*(p i).comp (C 2*X)).map (Rat.castHom ℂ)).eval (n:ℂ) = _
      rw [← map_natCast (Rat.castHom ℂ) n,eval_map_apply]
      simp [eval_comp]
    simpa only [ev, ←map_intCast (Rat.castHom ℂ),←map_mul,←map_sum,map_eq_zero] using hn
  have hn i : (P i).natDegree = (p i).natDegree := by
    dsimp only [P]
    rw [natDegree_map_eq_of_injective (Rat.castHom ℂ).injective,natDegree_C_mul (by positivity),
      natDegree_comp]
    norm_num [natDegree_C_mul_X]
  obtain ⟨c,hc,he⟩ := alternating_minimal_characteristic hr P ⟨0,hp⟩ hh
  have hd : OreSymbol.maxDegree P = rowDegree p := by simp only [OreSymbol.maxDegree, rowDegree, hn]
  rw [hd] at he
  have hval : (leadingColumn P (rowDegree p)).eval (-1) =
      ((∑ i, (p i).coeff (rowDegree p) : ℚ) : ℂ) * (2:ℂ)^rowDegree p := by
    rw [leadingColumn, eval_finsetSum, Rat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [P, eval_mul, eval_C, eval_pow, eval_X, coeff_map, coeff_C_mul, scale_coeff]
    simp only [Rat.coe_castHom, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
    calc
      _ = ((p i).coeff (rowDegree p):ℂ) * 2^rowDegree p * (((-1:ℂ)*(-1))^i.val) := by
        rw [mul_pow]
        ring
      _ = _ := by simp
  intro hz
  rw [he, hz, Rat.cast_zero, zero_mul, eval_mul, eval_C, eval_prod] at hval
  apply mul_ne_zero hc _ hval
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  have hn' : (-1:ℝ) ≠ alternatingValue r i := by linarith [alternatingValue_pos r i]
  exact_mod_cast hn'

end
end BinomialPowerSums.RationalCertificate

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset Polynomial.Bivariate Filter
open scoped Classical
noncomputable section

/-- Coprimality already holds in the bivariate UFD. Extending to the
field of rational functions in the row shows that every common factor
depends only on the row. The denominator has unit leading coefficient,
which excludes a nonunit of this kind. -/
theorem PolynomialCertificate.reduced {m r q : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {A : ℚ[X][X]} (hA : PolynomialCertificate ε r q p A) :
    IsRelPrime A (rowTail r 0 (q*m)) := by
  intro D h₁ h₂
  have hB : (rowTail r 0 (q*m)).map parameter = block r (q*m) := by
    simp [rowTail, block, line, Polynomial.map_prod, RatFunc.algebraMap_X]
  have hd := Polynomial.map_dvd parameter h₂
  rw [hB] at hd
  have hdeg := natDegree_eq_zero_of_isUnit
    (hA.coprime.isRelPrime (Polynomial.map_dvd parameter h₁) hd)
  rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ)] at hdeg
  have hu := isUnit_of_dvd_unit (leadingCoeff_dvd_leadingCoeff h₂) (rowTail_unit r 0 (q*m))
  rw [eq_C_of_natDegree_eq_zero hdeg, leadingCoeff_C] at hu
  rw [eq_C_of_natDegree_eq_zero hdeg]
  exact hu.map C

private theorem PolynomialCertificate.nonzero {m r q : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {A : ℚ[X][X]} (hA : PolynomialCertificate ε r q p A)
    (hr : 0 < r) (hq : 0 < q) (hm : 0 < m) : A ≠ 0 := by
  intro h
  have hd := hA.degree
  rw [h, natDegree_zero] at hd
  have hh := Nat.mul_pos hr (Nat.mul_pos hq hm)
  omega

private theorem rowDegree_bound {m : ℕ} (p : Fin (m+1) → ℚ[X]) (i : Fin (m+1)) :
    (p i).natDegree ≤ rowDegree p :=
  le_sup (f:=fun j => (p j).natDegree) (mem_univ i)

/-- The full bidegree of the ordinary polynomial certificate. At every
multiple of six the `n`-degree falls short of the generic value by one. -/
theorem ordinary_bidegree {r : ℕ} (hr : 0 < r)
    (p : Fin ((r+1)/2+1) → ℚ[X]) (h0 : p 0 ≠ 0) (hl : p (Fin.last ((r+1)/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℚ)*(ordinary r (n+i.val):ℚ) = 0) :
    ∃ A : ℚ[X][X], PolynomialCertificate 1 r 1 p A ∧
      (swap A).natDegree + (if 6 ∣ r then 1 else 0) = rowDegree p + r*((r+1)/2-1) := by
  obtain ⟨A,ha⟩ := ordinary_polynomial_certificate hr p h0 hl h
  have hm : 0 < (r+1)/2 := by omega
  have hn := ha.nonzero hr Nat.one_pos hm
  obtain ⟨h₀,h₁⟩ := ordinary_top hr p h0 h
  refine ⟨A,ha,?_⟩
  have he : r*(1*((r+1)/2)) = r + r*((r+1)/2-1) := by
    conv_lhs => rw [one_mul, show (r+1)/2 = 1 + ((r+1)/2-1) by omega, Nat.mul_add, Nat.mul_one]
  split
  · rename_i h6
    have h' := ha.equation.row_degree_resonant one_ne_zero hr Nat.one_pos hm hn
      (rowDegree_bound p) (h₀.mpr h6) (h₁ h6)
    omega
  · rename_i h6
    have h' := (ha.equation.row_degree one_ne_zero hr hn (rowDegree_bound p)).2.mpr
      (h₀.not.mpr h6)
    omega

/-- The alternating numerator always attains the generic row degree. -/
theorem alternating_bidegree {r : ℕ} (hr : 2 ≤ r)
    (p : Fin (r/2+1) → ℚ[X]) (h0 : p 0 ≠ 0) (hl : p (Fin.last (r/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val*(p i).eval (2*(n:ℚ))*
      (alternating r (n+i.val):ℚ) = 0) :
    ∃ A : ℚ[X][X], PolynomialCertificate (-1) r 2 p A ∧
      (swap A).natDegree = rowDegree p + r*(2*(r/2)-1) := by
  obtain ⟨A,ha⟩ := alternating_polynomial_certificate hr p h0 hl h
  have hp : 0 < r := by omega
  have hn := ha.nonzero hp (by decide) (by omega)
  have h' := (ha.equation.row_degree (by norm_num) hp hn (rowDegree_bound p)).2.mpr
    (alternating_top hr p h0 h)
  have he : r*(2*(r/2)) = r + r*(2*(r/2)-1) := by
    conv_lhs => rw [show 2*(r/2) = 1 + (2*(r/2)-1) by omega, Nat.mul_add, Nat.mul_one]
  refine ⟨A,ha,?_⟩
  omega

end
end BinomialPowerSums.RationalCertificate

/-! ## Exact scalar factors away from resonance

In the nonresonant signs the homogeneous equation has zero kernel
even over a ring with zero divisors. Reduction modulo an arbitrary
polynomial in the row variable therefore detects all powers of each
factor at once.
-/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset
noncomputable section

private theorem nonresonant_kernel {R : Type*} [CommRing R] {x ε : R}
    {r : ℕ} {H : R[X]} (hu : IsUnit (ε * (-1)^r - 1))
    (he : C ε * (C x - X)^r * taylor 1 H = (X+1)^r * H) : H = 0 := by
  nontriviality R
  by_contra hn
  have hp : (C x-X)^r = C ((-1:R)^r)*(X-C x)^r := by
    rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul, neg_sub]
  have hm := (monic_X_sub_C x).pow r
  have hm' : ((X+1:R[X])^r).Monic := by simpa using (monic_X_add_C (1:R)).pow r
  have hd : ((X-C x)^r).natDegree = r := by
    rw [(monic_X_sub_C x).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hd' : ((X+1:R[X])^r).natDegree = r := by
    simpa using natDegree_pow_X_add_C r (1:R)
  have he₁ : ((X-C x)^r).coeff r = 1 :=
    (congrArg ((X-C x)^r).coeff hd.symm).trans hm.leadingCoeff
  have he₂ : ((X+1:R[X])^r).coeff r = 1 :=
    (congrArg ((X+1:R[X])^r).coeff hd'.symm).trans hm'.leadingCoeff
  have hc := congrArg (fun V : R[X] => V.coeff (r + H.natDegree)) he
  rw [hp, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le hd.le (natDegree_taylor H 1).le,
    coeff_mul_add_eq_of_natDegree_le hd'.le le_rfl, he₁, he₂, one_mul, one_mul,
    coeff_natDegree, coeff_taylor_natDegree] at hc
  obtain ⟨a,ha⟩ := hu.exists_left_inv
  apply leadingCoeff_ne_zero.mpr hn
  change ε * ((-1)^r * H.leadingCoeff) = H.leadingCoeff at hc
  linear_combination a * hc - H.leadingCoeff * ha

/-- For the odd ordinary and even alternating families this characterizes
the entire `n`-content of the numerator. The right side is equivalent to
divisibility by the gcd of the weighted row coefficients. -/
theorem RowIdentity.factor_dvd_iff {m r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]} (he : RowIdentity ε r q p 1 A)
    (hε : ε * (-1)^r ≠ 1) (d : ℚ[X]) :
    C d ∣ A ↔ ∀ i, d ∣ p i * risingRows r (q*i.val) := by
  refine ⟨he.factor_dvd hr hq, fun h => ?_⟩
  let f := AdjoinRoot.mk d
  have hz : (rowTarget r q p).map f = 0 := by
    rw [rowTarget, Polynomial.map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.map_mul, Polynomial.map_C, show f _ = 0 from AdjoinRoot.mk_eq_zero.mpr (h i),
      map_zero, zero_mul]
  have hu := ((sub_ne_zero.mpr hε).isUnit.map C).map f
  simp only [map_sub, map_mul, map_neg, map_one, map_pow] at hu
  have he' := congrArg (Polynomial.map f) (show _ = _ from he)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_taylor, map_one, hz,
    mul_zero, sub_eq_zero] at he'
  have ha := nonresonant_kernel hu he'
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply AdjoinRoot.mk_eq_zero.mp
  change f (A.coeff i) = 0
  rw [← coeff_map, ha, coeff_zero]

/-- A factor at a negative row divides every recurrence coefficient whose
shift falls short of that row. This direction holds for either sign and
arbitrary multiplicity. -/
theorem RowIdentity.lower_shifts {m r q j e : ℕ} (hr : 0 < r) (hq : 0 < q)
    {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]} (he : RowIdentity ε r q p 1 A)
    (hd : C ((X + (j:ℚ[X]))^e) ∣ A) (i : Fin (m+1)) (hi : q*i.val < j) :
    (X + (j:ℚ[X]))^e ∣ p i := by
  refine IsCoprime.dvd_of_dvd_mul_right ?_ (he.factor_dvd hr hq hd i)
  unfold risingRows
  apply IsCoprime.prod_right
  intro h hh
  apply IsCoprime.pow
  have hlt := mem_range.mp hh
  have hn : -(j:ℚ) ≠ -((h+1:ℕ):ℚ) := by
    intro hz
    have : j = h+1 := by exact_mod_cast neg_injective hz
    omega
  simpa only [map_neg, map_natCast, sub_neg_eq_add] using
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hn).isUnit

/-- In the nonresonant cases the lower shifts give the exact test at each
negative row, for every exponent up to and including `r`. -/
theorem RowIdentity.negative_row_iff {m r q j e : ℕ} (hr : 0 < r) (hq : 0 < q)
    {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]} (he : RowIdentity ε r q p 1 A)
    (hε : ε * (-1)^r ≠ 1) (hj : 0 < j) (hpow : e ≤ r) :
    C ((X + (j:ℚ[X]))^e) ∣ A ↔ ∀ i : Fin (m+1), q*i.val < j → (X + (j:ℚ[X]))^e ∣ p i := by
  refine ⟨he.lower_shifts hr hq, fun h => (he.factor_dvd_iff hr hq hε _).mpr ?_⟩
  intro i
  by_cases hi : q*i.val < j
  · exact dvd_mul_of_dvd_left (h i hi) _
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow _ hpow).trans
  have hd := dvd_prod_of_mem (fun a : ℕ => (X + ((a+1:ℕ):ℚ[X])) ^ r)
    (mem_range.mpr (show j-1 < q*i.val by omega))
  simpa only [risingRows, Nat.sub_add_cancel hj] using hd

/-- For odd ordinary exponents and even alternating exponents, the
coefficient bounds on all the lower shifts imply the simultaneous
certificate divisibility, including the factor at the origin. -/
theorem PolynomialCertificate.negative_product {m r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]} (hA : PolynomialCertificate ε r q p A)
    (hε : ε * (-1)^r ≠ 1) (e : ℕ → ℕ) (hb : ∀ j, 0 < j → j ≤ q*m → e j ≤ r)
    (h : ∀ j, 0 < j → j ≤ q*m → ∀ i : Fin (m+1),
      q*i.val < j → (X + (j:ℚ[X]))^(e j) ∣ p i) :
    X^r * C (∏ a ∈ range (q*m), (X + ((a+1:ℕ):ℚ[X]))^(e (a+1))) ∣ A := by
  obtain ⟨V,hV⟩ := hA.origin
  rw [hV]
  apply mul_dvd_mul_left
  rw [C_dvd_iff_dvd_coeff]
  intro k
  rw [← coeff_X_pow_mul _ r k, ← hV]
  apply prod_dvd_of_coprime
  · intro i _ j _ hij
    have hn : -((i+1:ℕ):ℚ) ≠ -((j+1:ℕ):ℚ) := by
      intro hz
      have : i+1 = j+1 := by exact_mod_cast neg_injective hz
      omega
    apply IsCoprime.pow
    simpa only [map_neg, map_natCast, sub_neg_eq_add] using
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hn).isUnit
  · intro i hi
    have hj : i+1 ≤ q*m := mem_range.mp hi
    have hd := (hA.equation.negative_row_iff hr hq hε (Nat.succ_pos i)
      (hb _ (Nat.succ_pos i) hj)).mpr (h _ (Nat.succ_pos i) hj)
    exact (C_dvd_iff_dvd_coeff _ _).mp hd _

end
end BinomialPowerSums.RationalCertificate
