import BinomialPowerSums.EvenPolynomial

/-! # Even multivariate sections of regular rational functions -/

namespace BinomialPowerSums.RationalDiagonals

open MvPowerSeries

noncomputable section

variable {ι : Type*}

/-- Keep the coefficients for which every index is even and divide the
multi-index by two. -/
def evenSection (F : MvPowerSeries ι ℚ) : MvPowerSeries ι ℚ := fun d => coeff (2 • d) F

private theorem evenSection_add (F G : MvPowerSeries ι ℚ) :
    evenSection (F+G) = evenSection F + evenSection G := by
  ext d
  rfl

private theorem evenSection_monomial_mul (m : ι →₀ ℕ) (a : ℚ) (F : MvPowerSeries ι ℚ) :
    evenSection (MvPowerSeries.monomial (2 • m) a * F) = monomial m a * evenSection F := by
  classical
  ext d
  change coeff (2 • d) (monomial (2 • m) a * F) = _
  rw [coeff_monomial_mul, coeff_monomial_mul]
  have hle : (2 : ℕ) • m ≤ 2 • d ↔ m ≤ d := by
    constructor
    · intro h i
      have he := h i
      simp only [two_nsmul, Finsupp.add_apply] at he
      omega
    · exact fun h => by simpa only [two_nsmul] using add_le_add h h
  by_cases hm : m ≤ d
  · rw [if_pos hm, if_pos (hle.mpr hm)]
    have hh : 2 • d - 2 • m = (2:ℕ) • (d-m) := by
      ext i
      simp only [two_nsmul, Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    rw [hh]
    rfl
  · rw [if_neg hm, if_neg (hle.not.mpr hm)]

private theorem evenSection_mul_expand (Q : MvPolynomial ι ℚ) (F : MvPowerSeries ι ℚ) :
    evenSection (((MvPolynomial.expand 2 Q : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ)*F) =
      (Q : MvPowerSeries ι ℚ)*evenSection F := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial d a => simp only [MvPolynomial.expand_monomial, MvPolynomial.coe_monomial, evenSection_monomial_mul]
  | add Q R hQ hR => simp only [map_add, MvPolynomial.coe_add, add_mul, evenSection_add, hQ, hR]

private theorem evenSection_polynomial (P : MvPolynomial ι ℚ) :
    ∃ P' : MvPolynomial ι ℚ, evenSection (P : MvPowerSeries ι ℚ) = P' := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    by_cases h : ∃ m : ι →₀ ℕ, (2:ℕ) • m = d
    · obtain ⟨m, rfl⟩ := h
      refine ⟨MvPolynomial.monomial m a, ?_⟩
      ext v
      change MvPolynomial.coeff (2•v) (MvPolynomial.monomial (2•m) a) =
        MvPolynomial.coeff v (MvPolynomial.monomial m a)
      simp only [MvPolynomial.coeff_monomial, nsmul_right_inj (by decide : 2 ≠ 0)]
    · refine ⟨0, ?_⟩
      ext v
      change MvPolynomial.coeff (2•v) (MvPolynomial.monomial d a) = MvPolynomial.coeff v 0
      have hn : d ≠ 2•v := fun hd => h ⟨v, hd.symm⟩
      simp [MvPolynomial.coeff_monomial, hn]
  | add P Q hp hq =>
    obtain ⟨T, ht⟩ := hp
    obtain ⟨U, hu⟩ := hq
    exact ⟨T+U, by rw [MvPolynomial.coe_add, evenSection_add, ht, hu, MvPolynomial.coe_add]⟩

/-- A multivariate rational series is regular here when its denominator has
nonzero constant term in some polynomial quotient presentation. -/
def RegularRationalSeries (F : MvPowerSeries ι ℚ) : Prop :=
  ∃ P Q : MvPolynomial ι ℚ, constantCoeff (Q : MvPowerSeries ι ℚ) ≠ 0 ∧
    (Q : MvPowerSeries ι ℚ) * F = (P : MvPowerSeries ι ℚ)

theorem RegularRationalSeries.evenSection [Fintype ι] [DecidableEq ι]
    {F : MvPowerSeries ι ℚ} (h : RegularRationalSeries F) : RegularRationalSeries (evenSection F) := by
  obtain ⟨P,Q,hQ,hF⟩ := h
  obtain ⟨K,T,hT,ht⟩ := exists_even_polynomial_multiple Q hQ
  obtain ⟨R,hr⟩ := evenSection_polynomial (K*P)
  refine ⟨R,T,ht, ?_⟩
  rw [← hr, ← evenSection_mul_expand, ← hT, MvPolynomial.coe_mul, MvPolynomial.coe_mul, mul_assoc, hF]

theorem RegularRationalSeries.rescale {F : MvPowerSeries ι ℚ} (h : RegularRationalSeries F)
    (a : ι → ℚ) : RegularRationalSeries (rescale a F) := by
  classical
  obtain ⟨P,Q,hQ,hF⟩ := h
  refine ⟨scalePolynomial a P, scalePolynomial a Q, ?_, ?_⟩
  · rw [coe_scalePolynomial, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    have hq : Q.coeff 0 ≠ 0 := hQ
    simpa using hq
  · rw [coe_scalePolynomial, coe_scalePolynomial, ← map_mul, hF]

end

end BinomialPowerSums.RationalDiagonals
