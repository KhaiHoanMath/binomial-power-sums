import BinomialPowerSums.CertificateNegativeJet

/-! # The normalized difference equation in the first possible degree

After cancellation modulo `(n+j)^r`, remove a common power `(n+j)^d`
and specialize at `n = -j`. The surviving shifts are precisely those
with `q*i < j`. Their summation polynomials are powers of rising products.
-/

namespace BinomialPowerSums.RationalCertificate.Negative
open Polynomial Finset
noncomputable section

/-- The indicated linear combination of powers of rising products. -/
def rowCombination {m : ℕ} (r q j : ℕ) (a : Fin (m+1) → ℚ) : ℚ[X] :=
  ∑ i ∈ univ.filter (fun i : Fin (m+1) => q*i.val < j),
    C (a i) * risingRows r (j-1-q*i.val)

theorem u_ne_zero (j : ℕ) : X + (j:ℚ[X]) ≠ 0 := by
  simpa using X_add_C_ne_zero (j:ℚ)

theorem specialize_u (j : ℕ) : specialize j (X + (j:ℚ[X])) = 0 := by
  simp [specialize]

private theorem prefix_at_row (r : ℕ) {a j : ℕ} (ha : a < j) :
    (rowTail r a (j-1)).map (specialize j) =
      C (((-1:ℚ)^r)^(j-1-a)) * risingRows r (j-1-a) := by
  let n := j-1-a
  let F (i : ℕ) := ((C (X + ((a+i+1:ℕ):ℚ[X])) - X)^r).map (specialize j)
  change (∏ i ∈ range n, (C (X + ((a+i+1:ℕ):ℚ[X])) - X)^r).map _ = _
  rw [Polynomial.map_prod, ← prod_range_reflect F n]
  have h (i : ℕ) (hi : i ∈ range n) :
      F (n-1-i) = C ((-1:ℚ)^r) * (X + ((i+1:ℕ):ℚ[X]))^r := by
    have hi' := mem_range.mp hi
    have he : a + (n-1-i) + 1 = j-(i+1) := by dsimp [n] at *; omega
    dsimp [F]
    rw [he, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
      map_pow, ← mul_pow]
    congr 1
    have hs : specialize j (X + ((j-(i+1):ℕ):ℚ[X])) = -((i+1:ℕ):ℚ) := by
      rw [map_add, map_natCast, Nat.cast_sub (show i+1 ≤ j by dsimp [n] at *; omega)]
      rw [show specialize j X = -(j:ℚ) from eval_X]
      ring
    rw [hs, map_neg, map_natCast, map_neg, map_one]
    ring
  rw [prod_congr rfl h, prod_mul_distrib, prod_const, card_range, ← map_pow]
  rfl

private theorem target_at_row {m q r j d : ℕ} {p : Fin (m+1) → ℚ[X]}
    (hj : 0 < j) (hL : j ≤ q*m) (hd : d < r)
    (hv : ∀ i, (X + (j:ℚ[X]))^d ∣ p i * risingRows r (q*i.val)) :
    ∃ (T : ℚ[X][X]) (a : Fin (m+1) → ℚ),
      rowTarget r q p = C ((X + (j:ℚ[X]))^d) * T ∧
      T.map (specialize j) = fallingBlock r (q*m-j) (0:ℚ) * rowCombination r q j a := by
  choose b hb using hv
  let T := ∑ i, C (b i) * rowTail r (q*i.val) (q*m)
  let a (i : Fin (m+1)) := specialize j (b i) * ((-1:ℚ)^r)^(j-1-q*i.val)
  refine ⟨T,a,?_,?_⟩
  · dsimp [T]
    rw [rowTarget, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hb, map_mul, mul_assoc]
  · dsimp [T]
    rw [Polynomial.map_sum, rowCombination, sum_filter, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Polynomial.map_mul, Polynomial.map_C]
    by_cases hi : q*i.val < j
    · rw [if_pos hi, rowTail_split r hi hL, Polynomial.map_mul, prefix_at_row r hi, fallingBlock_map,
        specialize_u]
      dsimp [a]
      rw [map_mul]
      ring
    · have ht : (X + (j:ℚ[X]))^d * (X + (j:ℚ[X])) ∣ (X + (j:ℚ[X]))^d * b i := by
        rw [← hb, ← pow_succ]
        exact (pow_dvd_pow _ hd).trans
          (dvd_mul_of_dvd_right (high_shift_dvd r hj (le_of_not_gt hi)) _)
      obtain ⟨v,hv⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ (u_ne_zero j))).mp ht
      rw [if_neg hi, hv, map_mul (specialize j), specialize_u, zero_mul, map_zero, zero_mul,
        mul_zero]

private theorem block_shift (r M : ℕ) :
    (C ((M:ℕ):ℚ) - X)^r * taylor 1 (fallingBlock r M (0:ℚ)) =
      C ((-1:ℚ)^r) * (X+1)^r * fallingBlock r M (0:ℚ) := by
  let f (i : ℕ) := (C ((0:ℚ) + (i:ℚ)) - X)^r
  have ht : taylor 1 (fallingBlock r M (0:ℚ)) =
      (∏ i ∈ range M, f i) * (C ((-1:ℚ)^r) * (X+1)^r) := by
    change (taylorEquiv (1:ℚ)) (∏ i ∈ range (M+1), f i) = _
    rw [prod_range_succ', map_mul, map_prod]
    congr 1
    · apply prod_congr rfl
      intro i _
      change taylor 1 (f (i+1)) = f i
      unfold f
      rw [taylor_pow, shift_line]
    · change taylor 1 (f 0) = _
      dsimp [f]
      rw [taylor_pow, map_sub, taylor_C, taylor_X, zero_add, map_zero,
        map_one, map_pow, ← mul_pow, map_neg, map_one, neg_one_mul, zero_sub]
  rw [ht, fallingBlock, prod_range_succ]
  dsimp [f]
  rw [zero_add]
  ring

private theorem block_nonzero (r M : ℕ) : fallingBlock r M (0:ℚ) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply pow_ne_zero
  rw [← neg_sub, neg_ne_zero]
  exact X_sub_C_ne_zero _

theorem LocalNumerator.factor {r j M d : ℕ} {A W V : ℚ[X][X]}
    (hW : LocalNumerator r j M A W) (hd : d < r)
    (hv : W = C ((X + (j:ℚ[X]))^d) * V) :
    ∃ B : ℚ[X][X], A = C ((X + (j:ℚ[X]))^d) * B ∧
      B.map (specialize j) = fallingBlock r M (0:ℚ) * V.map (specialize j) := by
  obtain ⟨Z,hZ⟩ := hW.congruent
  let u := X + (j:ℚ[X])
  have hp : C (u^d) * C (u^(r-d)) = C (u^r) := by
    rw [← map_mul, ← pow_add, Nat.add_sub_of_le hd.le]
  refine ⟨fallingBlock r M u * V + C (u^(r-d)) * Z, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add.mp hZ, hv, mul_add, ← mul_assoc (C (u^d)) (C (u^(r-d))), hp]
    dsimp [u]
    ring
  · dsimp [u]
    rw [Polynomial.map_add, Polynomial.map_mul, fallingBlock_map, specialize_u,
      Polynomial.map_mul, Polynomial.map_C, map_pow, specialize_u,
      zero_pow (show r-d ≠ 0 by omega), map_zero, zero_mul, add_zero]

/-- At the first possible order `d < r`, the normalized polynomial solves
a constant-sign difference equation with prescribed right-hand side. -/
theorem LocalNumerator.leading {r q m j d : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {A W V : ℚ[X][X]}
    (hW : LocalNumerator r j (q*m-j) A W) (he : RowIdentity ε r q p 1 A)
    (hq : 0 < q) (hj : 0 < j) (hL : j ≤ q*m) (hd : d < r)
    (hv : W = C ((X + (j:ℚ[X]))^d) * V) :
    ∃ a : Fin (m+1) → ℚ,
      C (ε * (-1)^r) * taylor 1 (V.map (specialize j)) - V.map (specialize j) =
        rowCombination r q j a := by
  obtain ⟨B,hA,hB⟩ := hW.factor hd hv
  obtain ⟨T,a,hT,ha⟩ := target_at_row hj hL hd
    (he.factor_dvd (by omega) hq ⟨B,hA⟩)
  have hc : C (C ε) * (C (X + ((q*m:ℕ):ℚ[X])) - X)^r * taylor 1 B - (X+1)^r * B =
      (X+1)^r * T := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero d (u_ne_zero j)))
    unfold RowIdentity at he
    rw [map_one, one_mul, hA, hT, taylor_mul, taylor_C] at he
    linear_combination he
  have hs := congrArg (Polynomial.map (specialize j)) hc
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_taylor, map_one] at hs
  have hx : specialize j (X + ((q*m:ℕ):ℚ[X])) = ((q*m-j:ℕ):ℚ) := by
    rw [map_add, map_natCast, Nat.cast_sub hL]
    rw [show specialize j X = -(j:ℚ) from eval_X]
    ring
  have hε : specialize j (C ε) = ε := eval_C
  rw [hx, hε, hB, ha, taylor_mul] at hs
  refine ⟨a, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero r
    (show (X+1:ℚ[X]) ≠ 0 by simpa using X_add_C_ne_zero (1:ℚ))) (block_nonzero r (q*m-j)))
  rw [map_mul]
  linear_combination hs - C ε * taylor 1 (V.map (specialize j)) * block_shift r (q*m-j)

end
end BinomialPowerSums.RationalCertificate.Negative
