import BinomialPowerSums.DivisorialAdapted
import BinomialPowerSums.DivisorialLogRestriction

/-! # Distinguished refinements of adapted charts

Shrinking an adapted chart to a distinguished open preserves the
normal equations, with one proviso. A component may disappear, in which
case its equation becomes a unit. Keeping the original index set works
even for these opens, including when there are no remaining components.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

private theorem localPrime {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (s : A) [IsLocalization.Away s B] {a : A}
    (ha : Prime a ∨ IsUnit a) (hr : IsLeftRegular a) :
    Prime (algebraMap A B a) ∨ IsUnit (algebraMap A B a) := by
  rcases ha with hp | hu
  · exact LogBoundary.prime_or_isUnit_localization (Submonoid.powers s) hp hr
  · exact Or.inr (hu.map _)

private theorem localEtale {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (s : A) (hs : @IsLocalization.Away A _ s B _ f.toRingHom.toAlgebra)
    {d : ℕ} (v : Fin d → A)
    (h : (MvPolynomial.aeval (R := K) v).toRingHom.FormallyEtale ∧
      (MvPolynomial.aeval (R := K) v).toRingHom.Flat) :
    (MvPolynomial.aeval (R := K) (fun i => f (v i))).toRingHom.FormallyEtale ∧
    (MvPolynomial.aeval (R := K) (fun i => f (v i))).toRingHom.Flat := by
  let := f.toRingHom.toAlgebra
  let := (MvPolynomial.aeval (R := K) v).toRingHom.toAlgebra
  let := (MvPolynomial.aeval (R := K) (fun i => f (v i))).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin d) K) A B :=
    IsScalarTower.of_algebraMap_eq fun a =>
      DFunLike.congr_fun (MvPolynomial.comp_aeval v f).symm a
  have : Algebra.FormallyEtale (MvPolynomial (Fin d) K) A := h.1
  have : Module.Flat (MvPolynomial (Fin d) K) A := h.2
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  have := IsLocalization.flat B (Submonoid.powers s)
  exact ⟨Algebra.FormallyEtale.comp (MvPolynomial (Fin d) K) A B,
    Module.Flat.trans (MvPolynomial (Fin d) K) A B⟩

namespace Adapted
variable {p : X ⟶ Spec (.of K)} {U V : Opens X}

/-- Restriction to a principal open preserves the adapted coordinates. -/
def restrict (C : Adapted p U V) (s : Γ(X, V)) : Adapted p U (X.basicOpen s) := by
  let A := (SchemeForms.regularAlgebras p).obj (op V)
  let B := (SchemeForms.regularAlgebras p).obj (op (X.basicOpen s))
  let a : A := s
  let i := (homOfLE (X.basicOpen_le s)).op
  let f : A →ₐ[K] B := ((SchemeForms.regularAlgebras p).map i).hom
  letI := f.toRingHom.toAlgebra
  have hs : IsLocalization.Away a B :=
    C.affine.isLocalization_of_eq_basicOpen s (homOfLE (X.basicOpen_le s)) rfl
  refine ⟨C.affine.basicOpen s, C.dim, C.I, fun j => f (C.coords j), C.normal,
    localEtale f a hs _ C.etale, fun j => localPrime (A := A) (B := B) a (C.prime j) (C.regular j),
    fun j => LogBoundary.isLeftRegular_localization (S := B) (Submonoid.powers a) (C.regular j), ?_⟩
  change X.basicOpen s ⊓ U = X.basicOpen (∏ j : C.I, f (C.equation j))
  calc
    _ = X.basicOpen s ⊓ (V ⊓ U) := by rw [← inf_assoc, inf_eq_left.mpr (X.basicOpen_le s)]
    _ = X.basicOpen s ⊓ X.basicOpen (∏ j : C.I, C.equation j) := congrArg _ C.cut
    _ = X.basicOpen (X.presheaf.map i (∏ j : C.I, C.equation j)) := (X.basicOpen_res _ i).symm
    _ = _ := congrArg (X.basicOpen (U := X.basicOpen s)) (map_prod f C.equation Finset.univ)

end Adapted

/-- It suffices to construct one adapted neighborhood of each point. -/
theorem adapted_isBasis (p : X ⟶ Spec (.of K)) (U : Opens X)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V)) :
    Opens.IsBasis (Set.range (fun V : {V : Opens X // Nonempty (Adapted p U V)} => V.val)) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W x} hx => ?_
  obtain ⟨V, hxV, ⟨C⟩⟩ := h x
  obtain ⟨s, hle, hs⟩ := C.affine.exists_basicOpen_le (V := W) ⟨x, hx⟩ hxV
  exact ⟨X.basicOpen s, ⟨⟨_, ⟨C.restrict s⟩⟩, rfl⟩, hs, hle⟩

end
end BinomialPowerSums.DivisorialLog
