import BinomialPowerSums.CertificateNegativeLead

/-! # Reduction of certificate divisibility to separation of polynomials

The argument works for either sign, including the resonant case. The
remaining hypothesis concerns only polynomials in `k` over `ℚ`. It
contains no recurrence coefficients or certificate. In the manuscript
it follows by applying a family of vertical contour integrals.
-/

namespace BinomialPowerSums.RationalCertificate.Negative
open Polynomial Finset
noncomputable section

/-- Separation of the selected rising powers from differences of
polynomials vanishing to order at least `s` at zero. -/
def Separates (r q m j : ℕ) (η : ℚ) (s : ℕ) : Prop :=
  ∀ (W : ℚ[X]) (a : Fin (m+1) → ℚ), X^s ∣ W →
    C η * taylor 1 W - W = rowCombination r q j a → rowCombination r q j a = 0

private theorem homogeneous {η : ℚ} (hη : η ≠ 0) {W : ℚ[X]} (h0 : X ∣ W)
    (he : C η * taylor 1 W - W = 0) : W = 0 := by
  have hz (k : ℕ) : W.eval (k:ℚ) = 0 := by
    induction k with
    | zero =>
      obtain ⟨P,hP⟩ := h0
      simp [hP]
    | succ k ih =>
      have ht := congrArg (eval (k:ℚ)) (sub_eq_zero.mp he)
      rw [eval_mul, eval_C, taylor_eval, ih] at ht
      rw [Nat.cast_succ]
      exact (mul_eq_zero.mp ht).resolve_left hη
  by_contra hW
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ)))
    ((Polynomial.finite_setOfPred_isRoot hW).subset (Set.range_subset_iff.mpr hz))

theorem LocalNumerator.vanish {r q m j e s : ℕ} {p : Fin (m+1) → ℚ[X]}
    {ε : ℚ} {A W : ℚ[X][X]} (hW : LocalNumerator r j (q*m-j) A W)
    (he : RowIdentity ε r q p 1 A) (hε : ε ≠ 0) (hq : 0 < q)
    (hj : 0 < j) (hL : j ≤ q*m) (hs : 0 < s) (hb : e + 2*s ≤ r+1)
    (hsep : Separates r q m j (ε * (-1)^r) s) :
    C ((X + (j:ℚ[X]))^e) ∣ W := by
  induction e with
  | zero => simp
  | succ d ih =>
    obtain ⟨V,hV⟩ := ih (by omega)
    obtain ⟨a,ha⟩ := hW.leading he hq hj hL (show d < r by omega) hV
    have hd : X^s ∣ V.map (specialize j) :=
      (pow_dvd_pow X (show s ≤ (r-d)/2 by omega)).trans (hW.initial hV)
    have hz := hsep _ _ hd ha
    have hzero := homogeneous (mul_ne_zero hε (pow_ne_zero r (by norm_num)))
      ((dvd_pow_self X hs.ne').trans hd) (ha.trans hz)
    obtain ⟨T,hT⟩ := specialize_zero hzero
    rw [hV, hT, pow_succ, map_mul, ← mul_assoc]
    exact dvd_mul_right ..

/-- At one negative row, a separating family at order `s` forces
every multiplicity `e` with `e + 2s ≤ r+1`. -/
theorem vanish_at_row {r q m j e s : ℕ} {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]}
    (hA : PolynomialCertificate ε r q p A) (hε : ε ≠ 0) (hq : 0 < q)
    (hj : 0 < j) (hL : j ≤ q*m) (hs : 0 < s) (hb : e + 2*s ≤ r+1)
    (hsep : Separates r q m j (ε * (-1)^r) s) :
    C ((X + (j:ℚ[X]))^e) ∣ A := by
  obtain ⟨W,hW⟩ := local_numerator hA hj hL
  have hd := hW.vanish hA.equation hε hq hj hL hs hb hsep
  have h₁ := (C.map_dvd (pow_dvd_pow (X + (j:ℚ[X])) (show e ≤ r by omega))).trans hW.congruent
  exact (dvd_sub_left (dvd_mul_of_dvd_right hd _)).mp h₁

/-- The exponent `(-d_j)₊` in Proposition A.4. -/
def expectedPower (r q m j : ℕ) : ℕ := (4/q)*(q*m-j) + 1 - r

/-- Both divisibility assertions at the negative rows, including the
simultaneous product with the origin factor. -/
def NegativeRowBounds {m : ℕ} (r q : ℕ) (p : Fin (m+1) → ℚ[X]) (A : ℚ[X][X]) : Prop :=
  (∀ j, 0 < j → j ≤ q*m → ∀ i : Fin (m+1), q*i.val < j →
    (X + (j:ℚ[X]))^(expectedPower r q m j) ∣ p i) ∧
    X^r * C (∏ j ∈ Icc 1 (q*m), (X + (j:ℚ[X]))^(expectedPower r q m j)) ∣ A

theorem bounds_of_separation {r q m : ℕ} {p : Fin (m+1) → ℚ[X]} {ε : ℚ} {A : ℚ[X][X]}
    (hA : PolynomialCertificate ε r q p A) (hε : ε ≠ 0) (hr : 0 < r) (hq : 0 < q)
    (hsep : ∀ j, 0 < j → j ≤ q*m → 0 < expectedPower r q m j →
      ∃ s, 0 < s ∧ expectedPower r q m j + 2*s ≤ r+1 ∧ Separates r q m j (ε*(-1)^r) s) :
    NegativeRowBounds r q p A := by
  have hd (j : ℕ) (hj : 0 < j) (hL : j ≤ q*m) :
      C ((X + (j:ℚ[X]))^(expectedPower r q m j)) ∣ A := by
    by_cases h : 0 < expectedPower r q m j
    · obtain ⟨s, hs, hb, he⟩ := hsep j hj hL h
      exact vanish_at_row hA hε hq hj hL hs hb he
    · simp [Nat.eq_zero_of_not_pos h]
  refine ⟨fun j hj hL => hA.equation.lower_shifts hr hq (hd j hj hL), ?_⟩
  obtain ⟨V,hV⟩ := hA.origin
  rw [hV]
  apply mul_dvd_mul_left
  rw [C_dvd_iff_dvd_coeff]
  intro k
  rw [← coeff_X_pow_mul _ r k, ← hV]
  apply prod_dvd_of_coprime
  · intro i _ j _ hij
    have hn : -(i:ℚ) ≠ -(j:ℚ) := neg_injective.ne (Nat.cast_injective.ne hij)
    apply IsCoprime.pow
    simpa only [map_neg, map_natCast, sub_neg_eq_add] using
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hn).isUnit
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact (C_dvd_iff_dvd_coeff _ _).mp (hd j h₁ h₂) _

end
end BinomialPowerSums.RationalCertificate.Negative
