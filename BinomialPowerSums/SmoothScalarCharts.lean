import BinomialPowerSums.RelativeKaehlerSheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Standard-smooth affine neighborhoods over a field

The sections of the structure sheaf carry the algebra structure induced
by the scheme morphism. For a smooth scheme over a field, every point
has an affine neighborhood on which this actual algebra is standard smooth. -/

namespace BinomialPowerSums.SchemeForms
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
set_option backward.isDefEq.respectTransparency false

theorem exists_standardSmooth_neighborhood [Smooth p] (x : X) :
    ∃ V : Opens X, x ∈ V ∧ IsAffineOpen V ∧ Algebra.IsStandardSmooth K ((regularAlgebras p).obj (op V)) := by
  obtain ⟨U, _, V, hV, hx, i, h⟩ := Smooth.exists_isStandardSmooth p x
  have hU : U = ⊤ := by
    apply top_unique
    intro y _
    have hy : y = p x := Subsingleton.elim (α := PrimeSpectrum K) _ _
    exact hy ▸ i hx
  subst U
  refine ⟨V,hx,hV,RingHom.isStandardSmooth_algebraMap.mp ?_⟩
  let e := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  have he : e.toRingHom.IsStandardSmooth :=
    RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth 0 _ (RingHom.IsStandardSmoothOfRelativeDimension.equiv e)
  exact h.comp he

/-- Standard-smooth affine opens form a basis, with their actual structure
algebras over K. -/
theorem isBasis_standardSmooth [Smooth p] : Opens.IsBasis
    {V : Opens X | IsAffineOpen V ∧ Algebra.IsStandardSmooth K ((regularAlgebras p).obj (op V))} := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨V, hxV, hV, hs⟩ := exists_standardSmooth_neighborhood p x
  obtain ⟨s, hVU, hxs⟩ := hV.exists_basicOpen_le (V := U) ⟨x,hx⟩ hxV
  let W := X.basicOpen s
  refine ⟨W, ⟨hV.basicOpen s, ?_⟩, hxs, hVU⟩
  let ρ := ((regularAlgebras p).map (homOfLE (X.basicOpen_le s)).op).hom
  let := hV.isLocalization_basicOpen s
  have hρ : ρ.toRingHom.IsStandardSmooth :=
    RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth 0 _
      (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
        (Rᵣ := Γ(X, X.basicOpen s)) s)
  have he : algebraMap K ((regularAlgebras p).obj (op W)) =
      ρ.toRingHom.comp (algebraMap K ((regularAlgebras p).obj (op V))) :=
    RingHom.ext fun c => (ρ.commutes c).symm
  apply RingHom.isStandardSmooth_algebraMap.mp
  rw [he]
  exact hρ.comp (RingHom.isStandardSmooth_algebraMap.mpr hs)

end
end BinomialPowerSums.SchemeForms
