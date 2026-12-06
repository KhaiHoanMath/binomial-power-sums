import BinomialPowerSums.AffineOpenFormSections

/-! # Differentiation and restriction on arbitrary affine opens

Both identifications are induced by the unit of sheafification. This
computes the actual differential and restriction, using ordinary exterior
differentials and functorial Kähler pullback along the restriction of rings.
-/
namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
set_option backward.isDefEq.respectTransparency false

theorem affineOpenExteriorIso_d (U : X.Opens) (hU : IsAffineOpen U) (n : ℕ) :
    ((sheafDeRhamComplex p).d n (n+1)).hom.app (op U) ≫ (affineOpenExteriorIso p U hU (n+1)).hom =
      (affineOpenExteriorIso p U hU n).hom ≫ (presheafDifferential (SchemeForms.regularAlgebras p) n).app (op U) := by
  let V := SchemeForms.regularAlgebras p
  let J := Opens.grothendieckTopology (TopCat.of X)
  let η (n : ℕ) := (toSheafify J (formPresheaf V n)).app (op U)
  let d := (presheafDifferential V n).app (op U)
  let δ := (sheafDifferential V n).hom.app (op U)
  have hu (j : ℕ) : IsIso (η j) := isIso_exteriorUnit_affineOpen p U hU j
  have h : d ≫ η (n+1) = η n ≫ δ := NatTrans.congr_app (toSheafify_naturality J (presheafDifferential V n)) (op U)
  change ((fromAlgebraPresheaf V).d n (n+1)).hom.app (op U) ≫ inv (η (n+1)) = inv (η n) ≫ d
  rw [fromAlgebraPresheaf_d]
  change δ ≫ inv (η (n+1)) = inv (η n) ≫ d
  apply (cancel_mono (η (n+1))).mp
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.assoc,h,IsIso.inv_hom_id_assoc]

theorem affineOpenExteriorIso_restrict {U W : X.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (j : W ⟶ U) (n : ℕ) :
    ((sheafDeRhamComplex p).X n).obj.map j.op ≫ (affineOpenExteriorIso p W hW n).hom =
      (affineOpenExteriorIso p U hU n).hom ≫ (formPresheaf (SchemeForms.regularAlgebras p) n).map j.op := by
  let P := formPresheaf (SchemeForms.regularAlgebras p) n
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of X)) P
  have h₁ : IsIso (η.app (op U)) := isIso_exteriorUnit_affineOpen p U hU n
  have h₂ : IsIso (η.app (op W)) := isIso_exteriorUnit_affineOpen p W hW n
  change _ ≫ inv (η.app (op W)) = inv (η.app (op U)) ≫ P.map j.op
  apply (cancel_mono (η.app (op W))).mp
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.assoc,η.naturality,IsIso.inv_hom_id_assoc]
  rfl

end
end BinomialPowerSums.UniversalExterior
