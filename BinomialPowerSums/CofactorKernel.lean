import BinomialPowerSums.CofactorDivisibilityEvaluation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots

/-!
# Nonvanishing of centered maximal minors

A vector in the kernel of the square submatrix extends to a dependence of
the polynomial columns by inserting zero at the omitted position. Once the
shift coefficients vanish, injectivity of the polynomial difference and
independence of the translated powers eliminate the remaining coefficients.
-/

namespace BinomialPowerSums.Cofactor

open Finset Polynomial
noncomputable section

/-- The polynomial difference is injective at the generic row. Evaluating
at `k = 0,1,...` forces all positive integers to be roots of its input. -/
theorem delta_kernel {r L : ℕ} {N ε : ℚ[X]} (hr : 0 < r)
    (hN : N = X + (L : ℚ[X])) (he : ε ≠ 0) (H : Polynomial ℚ[X])
    (h : delta N ε r H = 0) : H = 0 := by
  have hn (k : ℕ) : N - k ≠ 0 := by
    rw [hN, sub_ne_zero]
    intro hh
    apply X_ne_C ((k:ℚ) - (L:ℚ))
    rw [map_sub, map_natCast, map_natCast]
    exact eq_sub_iff_add_eq.mpr hh
  have step (k : ℕ) (hk : (k:ℚ[X]) ^ r * H.eval (k:ℚ[X]) = 0) :
      H.eval ((k+1 : ℕ) : ℚ[X]) = 0 := by
    have hh := congrArg (eval (k:ℚ[X])) h
    simp only [delta, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_add,
      eval_one, eval_zero, hk, sub_zero] at hh
    rw [Nat.cast_succ]
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero he (pow_ne_zero _ (hn k)))
  have roots (k : ℕ) : H.eval ((k+1 : ℕ) : ℚ[X]) = 0 := by
    induction k with
    | zero => exact step 0 (by simp [zero_pow hr.ne'])
    | succ k ih => exact step _ (by rw [ih, mul_zero])
  apply eq_zero_of_infinite_isRoot
  have hi : Function.Injective (fun k : ℕ ↦ ((k+1 : ℕ) : ℚ[X])) :=
    Nat.cast_injective.comp Nat.succ_injective
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨k,rfl⟩
  exact roots k

private theorem delta_sum {n : ℕ} (N ε : ℚ[X]) (r : ℕ)
    (p : Fin (n+1) → ℚ[X]) (H : Fin (n+1) → Polynomial ℚ[X]) :
    delta N ε r (∑ b, p b • H b) = ∑ b, p b • delta N ε r (H b) := by
  rw [delta, Polynomial.sum_comp, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [delta, smul_comp, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
  ring

private def powerIndex (r q i : ℕ) : ℕ :=
  2 * (i - 1) + (r + (2 - q)) % 2 - r

private theorem powerIndex_injective {r q m i j : ℕ} (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r+1)/2 else r/2) (hi : m < i) (hj : m < j)
    (h : powerIndex r q i = powerIndex r q j) : i = j := by
  unfold powerIndex at h
  rcases hq with rfl | rfl <;> norm_num at hm h <;> omega

/-- Independence of the certificate columns follows after translating
their common center back to the origin. -/
private theorem powers_kernel {r q m n : ℕ} (c d : ℚ[X])
    (hq : q = 1 ∨ q = 2) (hm : m = if q = 1 then (r+1)/2 else r/2)
    (p : Fin (n+1) → ℚ[X]) (hp : ∀ b, b.val ≤ m → p b = 0)
    (h : (∑ b, p b • powers c d r q b) = 0) : p = 0 := by
  have he := congrArg (taylor (c+d)) h
  have ht (b : Fin (n+1)) : taylor (c+d) (powers c d r q b) =
      X ^ powerIndex r q b.val := by
    rw [powers, taylor_pow, taylor_apply, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    rfl
  simp only [map_sum, map_smul, ht, map_zero] at he
  funext b
  by_cases hb : b.val ≤ m
  · exact hp b hb
  have hcoeff := congrArg (fun P : Polynomial ℚ[X] ↦ P.coeff (powerIndex r q b.val)) he
  simp only [finsetSum_coeff, smul_eq_C_mul, coeff_C_mul_X_pow, coeff_zero] at hcoeff
  rw [sum_eq_single b] at hcoeff
  · simpa using hcoeff
  · intro i _ hi
    by_cases him : i.val ≤ m
    · simp [hp i him]
    exact if_neg (fun hbi ↦ hi (Fin.ext (powerIndex_injective hq hm
      (Nat.lt_of_not_ge him) (Nat.lt_of_not_ge hb) hbi.symm)))
  · simp

/-- No relation supported only on the difference columns can be nonzero. -/
theorem centered_difference_kernel {r q m n : ℕ} (c d ε : ℚ[X])
    (hr : 0 < r) (hq : q = 1 ∨ q = 2) (hm : m = if q = 1 then (r+1)/2 else r/2)
    (hc : 2*c = X + ((q*m : ℕ) : ℚ[X])) (hε : ε = if q = 1 then 1 else -1)
    (p : Fin (n+1) → ℚ[X]) (hp : ∀ b, b.val ≤ m → p b = 0)
    (h : (∑ b, p b • cofactorColumn X (2*c) ε d r q m 0 (powers c d r q) b) = 0) :
    p = 0 := by
  apply powers_kernel c d hq hm p hp
  have hne : ε ≠ 0 := by rw [hε]; split <;> simp
  apply delta_kernel hr hc hne
  rw [delta_sum]
  refine Eq.trans (sum_congr rfl ?_) h
  intro b _
  by_cases hb : b.val ≤ m
  · rw [hp b hb, zero_smul, zero_smul]
  · rw [cofactorColumn, if_neg hb]

/-- If no nontrivial relation can omit a given column, its signed
maximal minor is nonzero over the coefficient domain. -/
theorem signedMinor_ne_of_kernel {O : Type*} [CommRing O] [IsDomain O] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n+1)) O) (a : Fin (n+1))
    (hker : ∀ p : Fin (n+1) → O,
      (∑ b, p b • (fun i ↦ A i b)) = (0 : Fin n → O) → p a = 0 → p = 0) :
    signedMinor A a ≠ 0 := by
  unfold signedMinor
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro hz
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let p : Fin (n+1) → O := a.insertNth 0 v
  have ha : p a = 0 := Fin.insertNth_apply_same _ _ _
  have he (j : Fin n) : p (a.succAbove j) = v j :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have hp : (∑ b, p b • (fun i ↦ A i b)) = (0 : Fin n → O) := by
    rw [Fin.sum_univ_succAbove _ a, ha, zero_smul, zero_add]
    funext i
    rw [Finset.sum_apply]
    refine Eq.trans ?_ (congrFun h i)
    rw [Matrix.mulVec_apply, dotProduct]
    apply sum_congr rfl
    intro j _
    rw [Pi.smul_apply, he, smul_eq_mul, mul_comm]
    rfl
  have hp0 := hker p hp ha
  apply hv
  funext j
  rw [← he, hp0, Pi.zero_apply, Pi.zero_apply]

/-- Convert a relation in centered coordinates into a polynomial identity. -/
theorem centered_relation {r q m n : ℕ} (c d ε : ℚ[X])
    (hq : q = 1 ∨ q = 2) (hm : m = if q = 1 then (r+1)/2 else r/2)
    (hN : n = r*(q*m)/2 + 1) (hd : 2*d = 1) (hε : ε = if q = 1 then 1 else -1)
    (p : Fin (n+1) → ℚ[X]) (hp : (∑ b, p b • (fun i ↦
      centeredMatrix r q m n c d ε i b)) = (0 : Fin n → ℚ[X])) :
    (∑ b, p b • cofactorColumn X (2*c) ε d r q m 0 (powers c d r q) b) = 0 := by
  have he := congrArg (evenPolynomial c n) hp
  rw [map_sum, map_zero] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro b _
  rw [map_smul]
  exact congrArg (p b • ·) (evenPolynomial_coordinates c n _
    (cofactorColumn_degree (j := 0) X c d ε hq hm (by omega) b)
    (cofactorColumn_invariant X c d ε hq hm hd hε b)).symm

/-- A dependence omitting the chosen shift would give a dependence
supported only on difference columns, which have trivial kernel. -/
theorem centered_minor_ne_zero {r q m n : ℕ} (c d ε : ℚ[X]) (a : Fin (n+1))
    (hr : 0 < r) (hn : m ≤ n) (ha : a.val ≤ m) (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r+1)/2 else r/2) (hN : n = r*(q*m)/2 + 1)
    (hc : 2*c = X + ((q*m : ℕ) : ℚ[X])) (hd : 2*d = 1)
    (hε : ε = if q = 1 then 1 else -1)
    (hdrop : ∀ p : Fin (n+1) → ℚ[X],
      (∑ b, p b • cofactorColumn X (2*c) ε d r q m 0 (powers c d r q) b) = 0 →
      p a = 0 → ∀ b : Fin (n+1), b.val ≤ m → p b = 0) :
    signedMinor (centeredMatrix r q m n c d ε) a ≠ 0 := by
  let shift : Fin (m+1) → Fin (n+1) := Fin.castLE (Nat.succ_le_succ hn)
  let omitted : Fin (m+1) := ⟨a.val, Nat.lt_succ_of_le ha⟩
  apply signedMinor_ne_of_kernel _ (shift omitted)
  intro p hp hpa
  have he := centered_relation c d ε hq hm hN hd hε p hp
  exact centered_difference_kernel c d ε hr hq hm hc hε p (hdrop p he hpa) he

end
end BinomialPowerSums.Cofactor
