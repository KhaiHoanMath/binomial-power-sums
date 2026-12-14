import BinomialPowerSums.PolynomialTranslationSpace
import BinomialPowerSums.PolynomialOrbitIndependence

/-!
# Independence from a full constant translation block

A translation block with coordinates in an infinite constant field is
sufficient even when the relation coefficients lie in a larger base
field. Any invertible linear change of translation coordinates is
allowed. Polynomial evaluation on the infinite constant box gives the
result directly.
-/

namespace BinomialPowerSums.PolynomialTranslation

open MvPolynomial PolynomialOrbit
noncomputable section

variable {C K L ι : Type*} [Field C] [Infinite C] [Field K] [Field L]
  [Algebra C L] [Algebra K L] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A full constant translation block preserves only the zero polynomial
relations, after any surjective linear change of coordinates. -/
theorem independent_of_constant_translations (T : (ι → L) →ₗ[L] (ι → L))
    (hT : Function.Surjective T) (u : ι → L)
    (htranslations : ∀ c : ι → C, ∀ P : MvPolynomial ι K,
      aeval u P = 0 →
      aeval (fun i => u i+T (fun j => algebraMap C L (c j)) i) P = 0) :
    AlgebraicIndependent K u := by
  classical
  apply algebraicIndependent_iff.mpr
  intro P hP
  let Q : MvPolynomial ι L :=
    eval₂Hom (MvPolynomial.C.comp (algebraMap K L))
      (fun i => MvPolynomial.C (u i)+linearForms T i) P
  have he (x : ι → L) : eval x Q = aeval (fun i => u i+T x i) P := by
    change eval x (eval₂ (MvPolynomial.C.comp (algebraMap K L))
      (fun i => MvPolynomial.C (u i)+linearForms T i) P) = _
    rw [eval_eval₂]
    have hc : (eval x).comp (MvPolynomial.C.comp (algebraMap K L)) = algebraMap K L := by
      ext a
      simp
    rw [hc]
    simp only [map_add,eval_C,eval_linearForms,aeval_def]
  have hQ : Q = 0 := eq_zero_of_constant_nonzero_values (C := C) Q (by
    intro c _
    rw [he]
    exact htranslations c P hP)
  have hz (x : ι → L) : aeval x P = 0 := by
    obtain ⟨y,hy⟩ := hT (x-u)
    have h := he y
    rw [hQ,map_zero,hy] at h
    have hx : (fun i => u i+(x-u) i) = x := by funext i; simp
    rw [hx] at h
    exact h.symm
  apply MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [map_zero]
  let : Infinite L := Infinite.of_injective (algebraMap C L) (algebraMap C L).injective
  apply MvPolynomial.funext
  intro x
  simpa only [eval_map,aeval_def,map_zero] using hz x

/-- Relation-preserving base-field directions covering a full constant
linear block imply algebraic independence over that base. -/
theorem independent_of_constant_directions (T : (ι → L) →ₗ[L] (ι → L))
    (hT : Function.Surjective T) (u : ι → L) (v : (ι → C) → ι → K)
    (hv : ∀ c i, algebraMap K L (v c i) = T (fun j => algebraMap C L (c j)) i)
    (hpres : ∀ c, Preserves u (v c)) : AlgebraicIndependent K u := by
  apply independent_of_constant_translations (C := C) T hT u
  intro c P hP
  simpa only [hv] using hpres c P hP

end
end BinomialPowerSums.PolynomialTranslation
