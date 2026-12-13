import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Smooth.Flat

/-! # Reducedness of smooth affine coordinate algebras

Locally a smooth algebra over a field is étale over a polynomial
algebra. Flatness embeds the étale algebra into its generic fibre,
and the latter is unramified over a field, hence reduced.
-/

namespace BinomialPowerSums.MiddleDescent
open scoped TensorProduct

/-- An étale algebra over an integral domain is reduced, by passage to
the generic fibre. -/
theorem reduced_etale (R A : Type*) [CommRing R] [IsDomain R] [CommRing A]
    [Algebra R A] [Algebra.Etale R A] : IsReduced A := by
  let F := FractionRing R
  let i : A →ₐ[R] F ⊗[R] A := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R F)
  have : IsReduced (F ⊗[R] A) :=
    Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[R] A)
  exact isReduced_of_injective i.toRingHom hi

/-- Smooth affine algebras over a field are reduced. -/
theorem reduced_smooth (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.Smooth K A] : IsReduced A := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro m hm
  obtain ⟨f,hf,n,_,_,_⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := K) (p := m)
  have : IsReduced (Localization.Away f) :=
    reduced_etale (MvPolynomial (Fin n) K) (Localization.Away f)
  have hz := (hx.map (algebraMap A (Localization.Away f))).eq_zero
  obtain ⟨c,hc⟩ := (IsLocalization.map_eq_zero_iff (.powers f) _ _).mp hz
  apply (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mpr
  exact ⟨⟨c.val, Submonoid.powers_le.mpr (show f ∈ m.primeCompl from hf) c.property⟩,hc⟩

end BinomialPowerSums.MiddleDescent
