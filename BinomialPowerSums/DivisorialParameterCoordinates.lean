import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Flat

/-! # Including the rational parameter as a coordinate

The map ℚ[z,x₁,…,xₙ] → ℚ(z)[x₁,…,xₙ] inverts the nonzero polynomials
in the parameter. It is flat and formally étale. A chart over ℚ(z) thus
gives an absolute chart over ℚ with an extra coordinate, even though
the absolute coordinate map need not be of finite presentation.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open MvPolynomial
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false

private theorem formallyEtale_bijective {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Bijective f) : f.FormallyEtale := by
  let := f.toAlgebra
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId R S) hf)

private def splitParameter (n : ℕ) :
    MvPolynomial (Fin (n+1)) ℚ ≃ₐ[ℚ] MvPolynomial (Fin n) (Polynomial ℚ) :=
  (renameEquiv ℚ (_root_.finSuccEquiv n)).trans (optionEquivRight ℚ (Fin n))

private def invertParameter (n : ℕ) :
    MvPolynomial (Fin (n+1)) ℚ →+* MvPolynomial (Fin n) K :=
  (MvPolynomial.map (algebraMap (Polynomial ℚ) K)).comp (splitParameter n).toRingEquiv.toRingHom

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem invertParameter_spec (n : ℕ) :
    (invertParameter n).FormallyEtale ∧ (invertParameter n).Flat := by
  let R := MvPolynomial (Fin n) (Polynomial ℚ)
  let S := MvPolynomial (Fin n) K
  let M : Submonoid R := (nonZeroDivisors (Polynomial ℚ)).map C
  have : IsLocalization M S := MvPolynomial.isLocalization (nonZeroDivisors (Polynomial ℚ)) K
  have he : (algebraMap R S).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization M)
  have hf : (algebraMap R S).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S M)
  exact ⟨(formallyEtale_bijective (splitParameter n).toRingEquiv.toRingHom
    (splitParameter n).bijective).comp he,
    (RingHom.Flat.of_bijective (f := (splitParameter n).toRingEquiv.toRingHom)
      (splitParameter n).bijective).comp hf⟩

variable {A : Type} [CommRing A] [Algebra K A] {n : ℕ} (v : Fin n → A)

/-- The absolute coordinates list the parameter first. -/
def absoluteCoords : Fin (n+1) → A := Fin.cons (algebraMap K A RatFunc.X) v

@[simp] theorem absoluteCoords_zero : absoluteCoords v 0 = algebraMap K A RatFunc.X := rfl

@[simp] theorem absoluteCoords_succ (i : Fin n) : absoluteCoords v i.succ = v i := rfl

variable [Algebra ℚ A]

private theorem absoluteCoords_map :
    (aeval (R := ℚ) (absoluteCoords v)).toRingHom =
      (aeval (R := K) v).toRingHom.comp (invertParameter n) := by
  refine MvPolynomial.ringHom_ext ?_ ?_
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim
      ((aeval (R := ℚ) (absoluteCoords v)).toRingHom.comp C)
      (((aeval (R := K) v).toRingHom.comp (invertParameter n)).comp C)) c
  · intro i
    change aeval (R := ℚ) (absoluteCoords v) (X i) =
      aeval (R := K) v (MvPolynomial.map (algebraMap (Polynomial ℚ) K) (splitParameter n (X i)))
    rw [aeval_X, splitParameter, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
    cases i using Fin.cases with
    | zero => rw [finSuccEquiv_zero, optionEquivRight_X_none, map_C, RatFunc.algebraMap_X,
        aeval_C, absoluteCoords_zero]
    | succ j => rw [finSuccEquiv_succ, optionEquivRight_X_some, map_X, aeval_X, absoluteCoords_succ]

/-- Formal étaleness and flatness are preserved on including the parameter. -/
theorem absoluteCoords_spec
    (h : (aeval (R := K) v).toRingHom.FormallyEtale ∧ (aeval (R := K) v).toRingHom.Flat) :
    (aeval (R := ℚ) (absoluteCoords v)).toRingHom.FormallyEtale ∧
    (aeval (R := ℚ) (absoluteCoords v)).toRingHom.Flat := by
  rw [absoluteCoords_map]
  exact ⟨(invertParameter_spec n).1.comp h.1, (invertParameter_spec n).2.comp h.2⟩

end
end BinomialPowerSums.DivisorialLog
