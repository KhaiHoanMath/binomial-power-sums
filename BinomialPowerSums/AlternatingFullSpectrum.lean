import BinomialPowerSums.CertificateSpectrum
import BinomialPowerSums.SpectralDescent
import BinomialPowerSums.BackwardSymbol

/-! # The full trigonometric spectrum of the common alternating recurrence -/

namespace BinomialPowerSums
open Polynomial Finset Filter Telescoping CommonBasis Spectra Companions Moment

noncomputable section

/-- For every exponent at least two, there is one authentic rational
backward recurrence for the alternating seed and all its admissible
companions whose entire characteristic is the predicted spectral product.
The reversed coefficient order converts backward shifts to forward shifts. -/
theorem alternating_full_telescoper (r : ℕ) (hr : 2≤r) :
    ∃ P : Fin (r/2+1) → ℚ[X], P 0 ≠ 0 ∧ P (Fin.last (r/2)) ≠ 0 ∧
      (∀ J, 2*J<r → SolvesBackward P (alternatingCompanion r J)) ∧
      ∃ D, (∀ i, (P i).natDegree ≤ D) ∧ ∃ c : ℂ, c ≠ 0 ∧
        leadingColumn (fun i => (P i.rev).map (Rat.castHom ℂ)) D =
          C c * ∏ k : Fin (r/2), (X - C (alternatingValue r k:ℂ)) := by
  obtain ⟨T⟩ := exists_clearedCertificate r 0 (by omega) (by decide)
  let p (i : Fin (r/2+1)) := (T.signedBackward i.rev).map (Rat.castHom ℂ)
  let D := OreSymbol.maxDegree p
  have hd (i : Fin (r/2+1)) : (T.signedBackward i).natDegree ≤ D := by
    simpa [p] using OreSymbol.degree_le_max p i.rev
  have hv : ∃ i, p i ≠ 0 := by
    obtain ⟨i,hi⟩ := T.signed_nonzero
    exact ⟨i.rev,by simpa [p] using Polynomial.map_ne_zero (f:=Rat.castHom ℂ) hi⟩
  have hz : leadingColumn p D ≠ 0 := OreSymbol.column_ne_zero hv
  have hroot (k : Fin (r/2)) : (leadingColumn p D).IsRoot (alternatingValue r k:ℂ) := by
    have he := T.alternating_reversed_root (by omega) D (fun i => (T.signed_natDegree i) ▸ hd i) k
    simp only [IsRoot,leadingColumn,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    rw [← he]
    apply Fintype.sum_equiv (Fin.revPerm) _ _
    intro i
    simp [p,Fin.val_rev,width,show r/2-(r/2-i.val)=i.val by have := i.isLt; omega]
  have hdiv : (∏ k : Fin (r/2), (X-C (alternatingValue r k:ℂ))) ∣ leadingColumn p D :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C
      (Complex.ofReal_injective.comp (alternating_strictAnti r).injective))
      (fun k => dvd_iff_isRoot.mpr (hroot k))
  have hep := T.signed_endpoints (by omega)
  exact ⟨T.signedBackward,hep.1,hep.2,T.signed_companion,D,hd,_,leadingCoeff_ne_zero.mpr hz,
    characteristic_eq_of_width _ p D hdiv⟩

/-- Once the least width is the full companion width, this same product
divides the characteristic of every complex annihilator of the alternating
seed, including nonminimal recurrences. -/
theorem alternating_characteristic_dvd_of_least_order {r M D : ℕ} (hr : 2≤r)
    (hm : HasLeastRecurrenceOrder (fun n => (alternating r n:ℂ)) (r/2))
    (p : Fin (M+1) → ℂ[X]) (hd : ∀ i, (p i).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ)*(alternating r (n+i.val):ℂ)=0) :
    (∏ k : Fin (r/2), (X-C (alternatingValue r k:ℂ))) ∣ leadingColumn p D := by
  obtain ⟨T⟩ := exists_clearedCertificate r 0 (by omega) (by decide)
  apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C
    (Complex.ofReal_injective.comp (alternating_strictAnti r).injective))
  intro k
  apply dvd_iff_isRoot.mpr
  apply OreSymbol.root_of_backward T.signedBackward T.signed_nonzero (T.alternating_backward (by omega))
    (by simpa using hm) _ _ p hd (by simpa using hu)
  intro B hB _
  exact T.alternating_reversed_root (by omega) B (fun i => (T.signed_natDegree i) ▸ hB i) k

end
end BinomialPowerSums
