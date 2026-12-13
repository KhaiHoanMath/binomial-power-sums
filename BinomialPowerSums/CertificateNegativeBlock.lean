import BinomialPowerSums.CertificateSupport
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Cancelling the moving poles at a negative row

Set `u = n + j`. We work over the ring modulo `u^r`, so no rational
functions in `k` or formal Laurent expansions are needed. The difference
equation first forces the last factor `(u + L - j - k)^r` to divide the
numerator. Descending in unit steps gives every factor down to `(u-k)^r`.
These factors are pairwise coprime even over the nonreduced row ring.
-/

namespace BinomialPowerSums.RationalCertificate.Negative
open Polynomial Finset
noncomputable section

variable {R : Type*} [CommRing R]

/-- The block of denominator factors starting at the selected row. -/
def fallingBlock (r M : ℕ) (u : R) : R[X] :=
  ∏ t ∈ range (M+1), (C (u + (t:R)) - X)^r

theorem fallingBlock_map {S : Type*} [CommRing S] (f : R →+* S) (r M : ℕ) (u : R) :
    (fallingBlock r M u).map f = fallingBlock r M (f u) := by
  simp only [fallingBlock, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, map_add, map_natCast, Polynomial.map_add,
    Polynomial.map_natCast]

theorem rowTail_split (r : ℕ) {a j L : ℕ} (ha : a < j) (hj : j ≤ L) :
    rowTail r a L = rowTail r a (j-1) * fallingBlock r (L-j) (X + (j:ℚ[X])) := by
  unfold rowTail fallingBlock
  rw [show L-a = (j-1-a)+(L-j+1) by omega, prod_range_add]
  congr 1
  apply prod_congr rfl
  intro t _
  rw [show a + (j-1-a+t) + 1 = j+t by omega, Nat.cast_add, add_assoc]

theorem high_shift_dvd {a j : ℕ} (r : ℕ) (hj : 0 < j) (ha : j ≤ a) :
    (X + (j:ℚ[X]))^r ∣ risingRows r a := by
  have hd := dvd_prod_of_mem (fun i : ℕ => (X + ((i+1:ℕ):ℚ[X])) ^ r)
    (mem_range.mpr (show j-1 < a by omega))
  simpa only [risingRows, Nat.sub_add_cancel hj] using hd

theorem block_target {r q j m : ℕ} (p : Fin (m+1) → ℚ[X]) (f : ℚ[X] →+* R)
    (hj : 0 < j) (hL : j ≤ q*m) (hf : f ((X + (j:ℚ[X]))^r) = 0) :
    fallingBlock r (q*m-j) (f (X + (j:ℚ[X]))) ∣ (rowTarget r q p).map f := by
  rw [rowTarget, Polynomial.map_sum]
  apply dvd_sum
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_C]
  by_cases hi : q*i.val < j
  · rw [rowTail_split r hi hL, Polynomial.map_mul, fallingBlock_map]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  · obtain ⟨v,hv⟩ := high_shift_dvd r hj (le_of_not_gt hi)
    rw [hv, map_mul f, map_mul f, hf, zero_mul, mul_zero, map_zero, zero_mul]
    exact dvd_zero _

section
variable [Algebra ℚ R]

private theorem nat_isUnit {i : ℕ} (hi : 0 < i) : IsUnit (i:R) := by
  simpa using (Nat.cast_ne_zero.mpr hi.ne' : (i:ℚ) ≠ 0).isUnit.map (algebraMap ℚ R)

private theorem lines_coprime {u : R} {i j : ℕ} (h : i ≠ j) :
    IsCoprime (C (u + (i:R)) - X) (C (u + (j:R)) - X) := by
  have hu : IsUnit (u + (i:R) - (u + (j:R))) := by
    rw [add_sub_add_left_eq_sub]
    simpa using (sub_ne_zero.mpr (Nat.cast_injective.ne h : (i:ℚ) ≠ j)).isUnit.map
      (algebraMap ℚ R)
  rw [← neg_sub X (C (u + (i:R))), ← neg_sub X (C (u + (j:R)))]
  exact (isCoprime_X_sub_C_of_isUnit_sub hu).neg_left.neg_right

private theorem offset_coprime {u : R} (hu : IsNilpotent u) {i : ℕ} (hi : 0 < i) :
    IsCoprime (C (u + (i:R)) - X) X := by
  have h := hu.isUnit_add_right_of_commute (nat_isUnit hi) (Commute.all _ _)
  have h' := isCoprime_X_sub_C_of_isUnit_sub
    (show IsUnit (u + (i:R) - 0) by rwa [sub_zero])
  rw [← neg_sub X (C (u + (i:R)))]
  simpa using h'.neg_left

omit [Algebra ℚ R] in
theorem shift_line (u : R) (i : ℕ) :
    taylor 1 (C (u + ((i+1:ℕ):R)) - X) = C (u + (i:R)) - X := by
  rw [map_sub, taylor_C, taylor_X, Nat.cast_succ, map_add, map_add, map_add, map_one]
  ring

theorem block_dvd {u : R} {r M : ℕ} {c : R} {A P : R[X]} (hu : IsNilpotent u)
    (he : C c * (C (u + (M:R)) - X)^r * taylor 1 A - (X+1)^r * A = (X+1)^r * P)
    (hp : fallingBlock r M u ∣ P) : fallingBlock r M u ∣ A := by
  let L (i : ℕ) := (C (u + (i:R)) - X)^r
  have hcancel (i : ℕ) (hi : i ≤ M) (hd : L i ∣ C c * L M * taylor 1 A) : L i ∣ A := by
    have h₁ : L i ∣ P := (dvd_prod_of_mem L (mem_range.mpr (Nat.lt_succ_of_le hi))).trans hp
    have h₂ : L i ∣ (X+1)^r * A := by
      rw [show (X+1)^r * A = C c * L M * taylor 1 A - (X+1)^r * P by
        dsimp [L]; linear_combination -he]
      exact dvd_sub hd (dvd_mul_of_dvd_right h₁ _)
    have h₃ : IsCoprime (C (u + (i:R)) - X) (X+1) := by
      have h := hu.isUnit_add_right_of_commute (nat_isUnit (Nat.succ_pos i)) (Commute.all _ _)
      have h' : IsUnit (u + (i:R) - (-1)) := by
        rw [sub_neg_eq_add, add_assoc, ← Nat.cast_succ]
        exact h
      rw [← neg_sub X (C (u + (i:R)))]
      simpa using (isCoprime_X_sub_C_of_isUnit_sub h').neg_left
    exact h₃.pow.dvd_of_dvd_mul_left h₂
  apply prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (lines_coprime hij).pow
  intro i hi
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  change L i ∣ A
  clear hi
  induction hle using Nat.decreasingInduction with
  | self => exact hcancel M le_rfl (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  | of_succ i hi ih =>
    apply hcancel i hi.le
    apply dvd_mul_of_dvd_right
    obtain ⟨Z,hZ⟩ := ih
    rw [hZ, taylor_mul]
    dsimp [L]
    rw [taylor_pow, shift_line]
    exact dvd_mul_right ..

theorem origin_after_block {u : R} {r M : ℕ} {W : R[X]} (hu : IsNilpotent u)
    (h : X^r ∣ fallingBlock r M u * W) :
    X^r ∣ (X-C u)^r * W := by
  rw [fallingBlock, prod_range_succ', Nat.cast_zero, add_zero, mul_assoc] at h
  have hc : IsCoprime (X^r) (∏ t ∈ range M, (C (u + ((t+1:ℕ):R)) - X)^r) := by
    apply IsCoprime.prod_right
    intro i _
    exact (offset_coprime hu (Nat.succ_pos i)).symm.pow
  have hd := hc.dvd_of_dvd_mul_left h
  rw [← neg_sub (C u) X, neg_pow, mul_assoc]
  exact dvd_mul_of_dvd_right hd _

end

/-- A polynomial representative of the normalized numerator modulo
`(n+j)^r`. The second condition encodes the origin constraint after
cancellation, still over a ring with nilpotents. -/
structure LocalNumerator (r j M : ℕ) (A W : ℚ[X][X]) : Prop where
  congruent : C ((X + (j:ℚ[X]))^r) ∣ A - fallingBlock r M (X + (j:ℚ[X])) * W
  origin : ∀ k < r, (X + (j:ℚ[X]))^r ∣ ((X - C (X + (j:ℚ[X])))^r * W).coeff k

theorem local_numerator {r q m j : ℕ} {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]}
    (hA : PolynomialCertificate ε r q p A) (hj : 0 < j) (hL : j ≤ q*m) :
    ∃ W : ℚ[X][X], LocalNumerator r j (q*m-j) A W := by
  let u := X + (j:ℚ[X])
  let f := AdjoinRoot.mk (u^r)
  have hf : f (u^r) = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  have hu : IsNilpotent (f u) := ⟨r, by rwa [← map_pow]⟩
  have he := congrArg (Polynomial.map f) (show _ = _ from hA.equation)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_taylor, map_one, one_mul] at he
  have hM : f (X + ((q*m:ℕ):ℚ[X])) = f u + ((q*m-j:ℕ):AdjoinRoot (u^r)) := by
    rw [← map_natCast f, ← map_add]
    dsimp [u]
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hL]
  rw [hM] at he
  obtain ⟨Z,hZ⟩ := block_dvd hu he (block_target p f hj hL hf)
  obtain ⟨W,rfl⟩ := Polynomial.map_surjective f AdjoinRoot.mk_surjective Z
  refine ⟨W, ?_, ?_⟩
  · rw [C_dvd_iff_dvd_coeff]
    intro i
    apply AdjoinRoot.mk_eq_zero.mp
    change f _ = 0
    rw [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, fallingBlock_map, hZ,
      sub_self, coeff_zero]
  · have hd := Polynomial.map_dvd f hA.origin
    rw [Polynomial.map_pow, Polynomial.map_X, hZ] at hd
    have hk := origin_after_block hu hd
    intro k hkr
    apply AdjoinRoot.mk_eq_zero.mp
    change f _ = 0
    rw [← coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    exact X_pow_dvd_iff.mp hk k hkr

end
end BinomialPowerSums.RationalCertificate.Negative
