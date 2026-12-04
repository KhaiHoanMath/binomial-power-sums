import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Integer coefficients of the cyclotomic spectra

The ordinary spectrum consists of the distinct nonzero values of `(1+z)^r`
at `z^r=1`. The alternating spectrum uses `-(1+z)^(2*r)` at `z^r=-1`.
We descend the product of the linear factors by taking its coefficients in
the ring of algebraic integers and then using Galois invariance.
-/

namespace BinomialPowerSums
namespace Characteristic

open Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- Nonzero spectral values, with repetitions removed *after* taking the image.
The integer parameters permit the same descent proof for both families. -/
def spectrum (K : Type*) [Field K] (r e : ℕ) (s t : ℤ) : Finset K := by
  classical
  exact ((nthRootsFinset r (s : K)).image fun z ↦ (t : K) * (1 + z) ^ e).erase 0

theorem mem_spectrum {r e : ℕ} (hr : 0 < r) {s t : ℤ} {x : K} :
    x ∈ spectrum K r e s t ↔ x ≠ 0 ∧ ∃ z : K, z ^ r = s ∧ (t : K) * (1 + z) ^ e = x := by
  classical
  simp [spectrum, mem_nthRootsFinset hr]

/-- Product of the distinct nonzero linear factors in the spectral variable. -/
def spectrumPolynomial (K : Type*) [Field K] (r e : ℕ) (s t : ℤ) : K[X] :=
  ∏ x ∈ spectrum K r e s t, (X - C x)

theorem spectrumPolynomial_monic (r e : ℕ) (s t : ℤ) :
    (spectrumPolynomial K r e s t).Monic := by
  exact monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x

theorem spectrumPolynomial_natDegree (r e : ℕ) (s t : ℤ) :
    (spectrumPolynomial K r e s t).natDegree = (spectrum K r e s t).card := by
  classical
  simp [spectrumPolynomial, natDegree_prod_of_monic, monic_X_sub_C]

private theorem integral_of_mem_spectrum {r e : ℕ} (hr : 0 < r) {s t : ℤ} {x : K}
    (hx : x ∈ spectrum K r e s t) : IsIntegral ℤ x := by
  obtain ⟨_, z, hz, rfl⟩ := (mem_spectrum hr).mp hx
  have hz' : IsIntegral ℤ z := by
    apply IsIntegral.of_pow hr
    rw [hz]
    exact isIntegral_algebraMap (x := s)
  exact (isIntegral_algebraMap (x := t)).mul ((isIntegral_one.add hz').pow _)

variable [CharZero K]

private theorem map_mem_spectrum {r e : ℕ} (hr : 0 < r) {s t : ℤ} {x : K}
    (σ : K ≃ₐ[ℚ] K) (hx : x ∈ spectrum K r e s t) : σ x ∈ spectrum K r e s t := by
  obtain ⟨hx, z, hz, rfl⟩ := (mem_spectrum hr).mp hx
  apply (mem_spectrum hr).mpr
  refine ⟨fun h ↦ hx (σ.injective (by simpa using h)), σ z, ?_, ?_⟩
  · simpa using congrArg σ hz
  · simp

private theorem map_spectrum {r e : ℕ} (hr : 0 < r) (s t : ℤ) (σ : K ≃ₐ[ℚ] K) :
    (spectrum K r e s t).map σ.toEquiv.toEmbedding = spectrum K r e s t := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    exact map_mem_spectrum hr σ hz
  · intro hx
    exact Finset.mem_map.mpr ⟨σ.symm x, map_mem_spectrum hr σ.symm hx, σ.apply_symm_apply x⟩

omit [CharZero K] in
private theorem coeff_integral {r e : ℕ} (hr : 0 < r) (s t : ℤ) (n : ℕ) :
    IsIntegral ℤ ((spectrumPolynomial K r e s t).coeff n) := by
  classical
  let S := spectrum K r e s t
  let A := integralClosure ℤ K
  let Q : A[X] := ∏ x : S, (X - C (⟨x.1, integral_of_mem_spectrum hr x.2⟩ : A))
  have hQ : Q.map A.val.toRingHom = spectrumPolynomial K r e s t := by
    simp [Q, S, spectrumPolynomial, Polynomial.map_prod]
    exact Finset.prod_attach _ (fun x : K ↦ (X - C x : K[X]))
  rw [← hQ, coeff_map]
  exact (Q.coeff n).property

/-- Integer descent for the spectral polynomial in a Galois field over the rationals. -/
theorem spectrumPolynomial_lifts [IsGalois ℚ K] {r : ℕ} (hr : 0 < r) (e : ℕ) (s t : ℤ) :
    spectrumPolynomial K r e s t ∈ lifts (Int.castRingHom K) := by
  classical
  apply (lifts_iff_coeff_lifts _).mpr
  intro n
  let P := spectrumPolynomial K r e s t
  have hrat : P.coeff n ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) _).mpr
    intro σ
    have hmap : P.map σ.toRingHom = P := by
      calc
        _ = ∏ x ∈ spectrum K r e s t, (X - C (σ x)) := by
          simp [P, spectrumPolynomial, Polynomial.map_prod]
        _ = ∏ x ∈ (spectrum K r e s t).map σ.toEquiv.toEmbedding, (X - C x) := by
          simp
        _ = P := by rw [map_spectrum hr s t σ]; rfl
    simpa [coeff_map] using congrArg (fun p : K[X] ↦ p.coeff n) hmap
  obtain ⟨q, hq⟩ := hrat
  have hint : IsIntegral ℤ (algebraMap ℚ K q) := by
    rw [hq]
    exact coeff_integral hr s t n
  have hqi : IsIntegral ℤ q := (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ K)).mp hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqi
  refine ⟨a, ?_⟩
  rw [← hq, ← ha]
  simp

end
end Characteristic
end BinomialPowerSums
