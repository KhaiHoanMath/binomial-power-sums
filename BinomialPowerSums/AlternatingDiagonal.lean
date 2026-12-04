import BinomialPowerSums.EvenSections
import BinomialPowerSums.OrdinaryDiagonal

/-! # Rational diagonals for the normalized alternating binomial sums -/

namespace BinomialPowerSums.RationalDiagonals

open Finset MvPowerSeries

noncomputable section

/-- Even extraction in all coordinates selects row `2n`. Negating the first
variable gives the normalization `(-1)^n` along the diagonal. -/
theorem alternating_isRationalDiagonalGerm (r : ℕ) (hr : 0 < r) :
    IsRationalDiagonalGerm (fun n => (alternating r n : ℚ)) := by
  let i₀ : Fin r := ⟨0, hr⟩
  let F := binomialArray i₀ (-1)
  have hF : RegularRationalSeries F :=
    ⟨1, arrayDenominator (-1), by rw [denominator_regular i₀]; norm_num,
      by simpa [F] using denominator_mul_array i₀ (-1)⟩
  let a := coordinateScale i₀ (-1)
  let G := rescale a (evenSection F)
  obtain ⟨P,Q,hq,heq⟩ := hF.evenSection.rescale a
  refine ⟨r, 0, P, Q, G, hq, heq, fun n _ => ?_⟩
  change (alternating r n : ℚ) = coeff (diagonalIndex r n) (rescale a (evenSection F))
  rw [coeff_rescale, show (diagonalIndex r n).prod (fun i k => a i ^ k) = (-1:ℚ)^n from
    coordinateScale_prod i₀ (-1) (diagonalIndex r n)]
  simp [alternating, evenSection, F, coeff_apply, binomialArray, column, diagonalIndex, separated, two_nsmul,
    two_mul]

/-- The rational diagonals in the allowed alternating companion range are
precisely the scalar multiples of the binomial sum on a tail. -/
theorem alternating_diagonal_iff (r J : ℕ) (hr : 2*J+1 < r) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = ∑ j ∈ range (J+1), c j * Companions.alternatingCompanion r j n) :
    IsRationalDiagonalGerm u ↔ J = 0 := by
  constructor
  · exact alternating_diagonal_implies_scalar r J hr c hc u hu
  · rintro rfl
    exact (alternating_isRationalDiagonalGerm r (by omega)).smul_of_tail (c 0)
      (N := N) (fun n hn => by simpa using hu n hn)

end

end BinomialPowerSums.RationalDiagonals
