import BinomialPowerSums.Characteristic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Integer spectral polynomials for the complex roots of unity -/

namespace BinomialPowerSums.Characteristic

open Polynomial
open scoped BigOperators

noncomputable section

/-- The relative algebraic closure contains every complex root of an integer. -/
private theorem root_mem_algebraicNumbers {r : ℕ} (hr : 0 < r) (s : ℤ) {z : ℂ}
    (hz : z ^ r = s) : z ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow hr
  rw [hz]
  simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (s : ℚ)))

/-- All complex solutions already occur in the algebraic closure of `ℚ` inside `ℂ`. -/
theorem complexSpectrum_lifts {r : ℕ} (hr : 0 < r) (e : ℕ) (s t : ℤ) :
    spectrumPolynomial ℂ r e s t ∈ lifts (Int.castRingHom ℂ) := by
  classical
  let A := algebraicClosure ℚ ℂ
  let ι : A ↪ ℂ := ⟨A.val, A.val.injective⟩
  have himage : (spectrum A r e s t).map ι = spectrum ℂ r e s t := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hy0, z, hz, hz'⟩ := (mem_spectrum hr).mp hy
      refine (mem_spectrum hr).mpr ⟨?_, (z : ℂ), ?_, ?_⟩
      · intro h
        exact hy0 (Subtype.ext h)
      · exact_mod_cast hz
      · change (t : ℂ) * (1+(z : ℂ))^e = (y : ℂ)
        simpa using congrArg A.val hz'
    · intro hx
      obtain ⟨hx0, z, hz, rfl⟩ := (mem_spectrum hr).mp hx
      let w : A := ⟨z, root_mem_algebraicNumbers hr s hz⟩
      let y : A := (t : A) * (1 + w) ^ e
      refine Finset.mem_map.mpr ⟨y, (mem_spectrum hr).mpr ⟨?_, w, ?_, rfl⟩, ?_⟩
      · intro h
        exact hx0 (by simpa [y, w] using congrArg A.val h)
      · apply Subtype.ext
        simpa [w] using hz
      · simp [ι, y, w]
  have hmap : (spectrumPolynomial A r e s t).map A.val.toRingHom =
      spectrumPolynomial ℂ r e s t := by
    unfold spectrumPolynomial
    rw [← himage]
    simp [Polynomial.map_prod, ι]
  have : IsAlgClosure ℚ A := by
    convert! (algebraicClosure.isAlgClosure ℚ ℂ) using 1
  obtain ⟨P, hP⟩ := (mem_lifts _).mp (spectrumPolynomial_lifts (K := A) hr e s t)
  apply (mem_lifts _).mpr
  refine ⟨P, ?_⟩
  rw [← hmap, ← hP, Polynomial.map_map]
  congr 1

/-- The two monic polynomials of Lemma `integral-characteristics`, in the manuscript's
root-of-unity description. -/
theorem integral_characteristics {r : ℕ} (hr : 0 < r) :
    (∃ H : ℤ[X], H.Monic ∧ H.map (Int.castRingHom ℂ) = spectrumPolynomial ℂ r r 1 1) ∧
    (∃ H : ℤ[X], H.Monic ∧ H.map (Int.castRingHom ℂ) = spectrumPolynomial ℂ r (2*r) (-1) (-1)) := by
  have descent (e : ℕ) (s t : ℤ) :
      ∃ H : ℤ[X], H.Monic ∧ H.map (Int.castRingHom ℂ) = spectrumPolynomial ℂ r e s t := by
    obtain ⟨H, hmap, _, hmonic⟩ := lifts_and_natDegree_eq_and_monic
      (complexSpectrum_lifts hr e s t) (spectrumPolynomial_monic r e s t)
    exact ⟨H, hmonic, hmap⟩
  exact ⟨descent r 1 1, descent (2*r) (-1) (-1)⟩

end
end BinomialPowerSums.Characteristic
