import BinomialPowerSums.RationalDiagonals
import Mathlib.Algebra.MvPolynomial.Expand

/-! # Even polynomial denominators for multivariate rational series -/

namespace BinomialPowerSums.RationalDiagonals

open Finset MvPolynomial

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Substitute `aᵢ Xᵢ` in each variable, using the monomial expansion. -/
def scalePolynomial (a : ι → ℚ) (P : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  ∑ d ∈ P.support, monomial d ((d.prod (fun i n => a i ^ n)) * P.coeff d)

omit [Fintype ι] in
private theorem coeff_scalePolynomial (a : ι → ℚ) (P : MvPolynomial ι ℚ) (d : ι →₀ ℕ) :
    (scalePolynomial a P).coeff d = (d.prod fun i n => a i ^ n) * P.coeff d := by
  classical
  simp only [scalePolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [MvPolynomial.notMem_support_iff.mp h]

omit [Fintype ι] in
theorem coe_scalePolynomial (a : ι → ℚ) (P : MvPolynomial ι ℚ) :
    ((scalePolynomial a P : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) =
      MvPowerSeries.rescale a (P : MvPowerSeries ι ℚ) := by
  ext d
  simp only [MvPolynomial.coeff_coe, coeff_scalePolynomial, MvPowerSeries.coeff_rescale]

/-- Scale the chosen coordinate and leave the others unchanged. -/
def coordinateScale (i : ι) (c : ℚ) (j : ι) : ℚ := if i = j then c else 1

theorem coordinateScale_prod (i : ι) (c : ℚ) (d : ι →₀ ℕ) :
    (d.prod fun j n => (coordinateScale i c j)^n) = c^(d i) := by
  rw [Finsupp.prod_fintype _ _ (by simp), Finset.prod_eq_single i]
  · simp [coordinateScale]
  · intro j _ h
    simp [coordinateScale, h.symm]
  · simp

private def flip (i : ι) (P : MvPolynomial ι ℚ) := scalePolynomial (coordinateScale i (-1)) P

private theorem flip_coeff (i : ι) (P : MvPolynomial ι ℚ) (d : ι →₀ ℕ) :
    (flip i P).coeff d = (-1:ℚ)^(d i)*P.coeff d := by
  rw [flip, coeff_scalePolynomial, coordinateScale_prod]

private theorem flip_twice (i : ι) (P : MvPolynomial ι ℚ) : flip i (flip i P) = P := by
  ext d
  rw [flip_coeff, flip_coeff, ← mul_assoc, ← mul_pow]
  simp

private theorem flip_commute (i j : ι) (P : MvPolynomial ι ℚ) :
    flip i (flip j P) = flip j (flip i P) := by
  ext d
  simp only [flip_coeff]
  ring

omit [Fintype ι] in
private theorem flip_mul (i : ι) (P Q : MvPolynomial ι ℚ) :
    flip i (P*Q) = flip i P * flip i Q := by
  apply MvPolynomial.coe_inj.mp
  simp only [flip, coe_scalePolynomial, MvPolynomial.coe_mul, map_mul]

private theorem flip_fixed_product (s : Finset ι) (Q : MvPolynomial ι ℚ)
    (hQ : Q.coeff 0 ≠ 0) : ∃ K : MvPolynomial ι ℚ,
      (K*Q).coeff 0 ≠ 0 ∧ ∀ i ∈ s, flip i (K*Q) = K*Q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simpa, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨K, hK, hfixed⟩ := ih
    let S := K*Q
    refine ⟨flip i S * K, ?_, ?_⟩
    · rw [mul_assoc]
      change (flip i S * S).coeff 0 ≠ 0
      rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq, flip_coeff]
      simpa [S] using mul_ne_zero hK hK
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [mul_assoc]
        change flip j (flip j S*S) = flip j S*S
        rw [flip_mul, flip_twice, mul_comm]
      · rw [mul_assoc]
        change flip j (flip i S*S) = flip i S*S
        rw [flip_mul, flip_commute j i, hfixed j hj]

/-- Every regular polynomial denominator divides an even polynomial whose
constant coefficient remains nonzero. -/
theorem exists_even_polynomial_multiple (Q : MvPolynomial ι ℚ) (hQ : Q.coeff 0 ≠ 0) :
    ∃ K T : MvPolynomial ι ℚ, K*Q = MvPolynomial.expand 2 T ∧ T.coeff 0 ≠ 0 := by
  obtain ⟨K, hk, hf⟩ := flip_fixed_product univ Q hQ
  let S := K*Q
  have hm (d : ι →₀ ℕ) (hd : d ∈ S.support) : ∃ v : ι →₀ ℕ, d = 2 • v := by
    have hev (i : ι) : Even (d i) := by
      have hc := congrArg (MvPolynomial.coeff d) (hf i (mem_univ _))
      rw [flip_coeff] at hc
      have hu := MvPolynomial.mem_support_iff.mp hd
      have hpow : (-1:ℚ)^(d i) = 1 := by
        apply mul_right_cancel₀ hu
        simpa [S] using hc
      exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℚ) ≠ 1)).mp hpow
    let v := Finsupp.equivFunOnFinite.symm (fun i => d i / 2)
    refine ⟨v, ?_⟩
    ext i
    obtain ⟨t, ht⟩ := hev i
    simp [v, ht, two_nsmul]
    omega
  choose v hv using hm
  let T : MvPolynomial ι ℚ := ∑ d ∈ S.support.attach, monomial (v d.1 d.2) (S.coeff d.1)
  have hT : MvPolynomial.expand 2 T = S := by
    rw [MvPolynomial.as_sum S]
    change MvPolynomial.expand 2 (∑ d ∈ S.support.attach, _) = _
    rw [map_sum]
    simp only [MvPolynomial.expand_monomial, ← hv]
    exact Finset.sum_attach S.support (fun v => monomial v (S.coeff v))
  refine ⟨K, T, hT.symm, ?_⟩
  rw [← MvPolynomial.coeff_expand_zero 2 (by decide) T, hT]
  exact hk

end

end BinomialPowerSums.RationalDiagonals
