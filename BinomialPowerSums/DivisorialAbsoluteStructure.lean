import BinomialPowerSums.DeRhamProjectionOnSchemes

/-! # Restricting the scalars of the presheaf of regular algebras

The comparison for a field tower is the identity on underlying rings.
The natural isomorphism is therefore transport along an equality of
presheaves. This permits replacing the base in the logarithmic lattice
without changing the underlying functions.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace UniversalExterior
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

private theorem eqToHom_of_identity {A : Type u} [CommRing A] (a b : Algebra k A)
    (f : @CommAlgCat.of k _ A _ a ⟶ @CommAlgCat.of k _ A _ b) (hf : ∀ x, f x = x) :
    ∃ h : @CommAlgCat.of k _ A _ a = @CommAlgCat.of k _ A _ b, f = eqToHom h := by
  have h : a = b := Algebra.algebra_ext a b fun c =>
    (hf _).symm.trans (@AlgHom.commutes k A A _ _ _ a b f.hom c)
  subst b
  refine ⟨rfl, ?_⟩
  ext x
  exact hf x

/-- The algebra presheaf for the absolute map is restriction of scalars. -/
theorem regularAlgebras_absoluteStructure (p : X ⟶ Spec (.of K)) (k : Type u)
    [Field k] [Algebra k K] :
    SchemeForms.regularAlgebras (absoluteStructure p k) =
      SchemeForms.regularAlgebras p ⋙ lowerAlgebras k K := by
  let e := structureAlgebrasBaseIso (k := k) p
  have h (V : (Opens X)ᵒᵖ) : ∃ h : (SchemeForms.regularAlgebras (absoluteStructure p k)).obj V =
      (SchemeForms.regularAlgebras p ⋙ lowerAlgebras k K).obj V, e.hom.app V = eqToHom h :=
    eqToHom_of_identity (A := X.presheaf.obj V) (k := k)
      ((SchemeForms.regularAlgebras (absoluteStructure p k)).obj V).algebra
      ((SchemeForms.regularAlgebras p ⋙ lowerAlgebras k K).obj V).algebra
      (e.hom.app V) (fun _ => rfl)
  exact Functor.ext_of_iso e (fun V => (h V).choose) (fun V => (h V).choose_spec)

end
end BinomialPowerSums.DivisorialLog
