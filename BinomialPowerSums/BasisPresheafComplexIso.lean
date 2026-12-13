import BinomialPowerSums.BasisComplexIso

/-! # Comparing complexes of presheaves on a basis

Here neither complex is assumed to consist of sheaves. A comparison
on a basis canonically identifies their sheafifications.
-/

namespace BinomialPowerSums.BasisSheafification
open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (hU : Opens.IsBasis (Set.range U))
local notation "J" => Opens.grothendieckTopology X
set_option backward.isDefEq.respectTransparency false

section Term
variable {P Q : X.Presheaf (ModuleCat.{u} K)}
    (e : (inducedFunctor U).op ⋙ P ⟶ (inducedFunctor U).op ⋙ Q)

private def liftToSheafify : (presheafToSheaf J (ModuleCat.{u} K)).obj P ⟶ (presheafToSheaf J (ModuleCat.{u} K)).obj Q :=
  ⟨sheafifyLift J (TopCat.Sheaf.restrictHomEquivHom P ((presheafToSheaf J (ModuleCat.{u} K)).obj Q) hU
    (e ≫ Functor.whiskerLeft _ (toSheafify J Q))) ((presheafToSheaf J (ModuleCat.{u} K)).obj Q).property⟩

private theorem liftToSheafify_at (i : ι) :
    (toSheafify J P).app (op (U i)) ≫ (liftToSheafify U hU e).hom.app (op (U i)) =
      e.app (op i) ≫ (toSheafify J Q).app (op (U i)) := by
  let a := e ≫ Functor.whiskerLeft (inducedFunctor U).op (toSheafify J Q)
  have h := NatTrans.congr_app (toSheafify_sheafifyLift J
    (TopCat.Sheaf.restrictHomEquivHom P ((presheafToSheaf J (ModuleCat.{u} K)).obj Q) hU a) ((presheafToSheaf J (ModuleCat.{u} K)).obj Q).property) (op (U i))
  exact h.trans (TopCat.Sheaf.extend_hom_app P ((presheafToSheaf J (ModuleCat.{u} K)).obj Q) hU a i)

private theorem liftToSheafify_comp
    (f : (inducedFunctor U).op ⋙ Q ⟶ (inducedFunctor U).op ⋙ P) (he : e ≫ f = 𝟙 _) :
    liftToSheafify U hU e ≫ liftToSheafify U hU f = 𝟙 _ := by
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ ((presheafToSheaf J (ModuleCat.{u} K)).obj P).property
  apply TopCat.Sheaf.hom_ext P ((presheafToSheaf J (ModuleCat.{u} K)).obj P) hU
  intro i
  change (toSheafify J P).app (op (U i)) ≫ ((liftToSheafify U hU e).hom.app (op (U i)) ≫
    (liftToSheafify U hU f).hom.app (op (U i))) = _ ≫ 𝟙 _
  rw [← Category.assoc, liftToSheafify_at, Category.assoc, liftToSheafify_at, ← Category.assoc]
  have hi : e.app (op i) ≫ f.app (op i) = 𝟙 _ := NatTrans.congr_app he (op i)
  rw [hi]
  exact (Category.id_comp ((toSheafify J P).app (op (U i)))).trans (Category.comp_id _).symm
end Term

section Comparison
variable {P Q P' Q' : X.Presheaf (ModuleCat.{u} K)}
    (e : (inducedFunctor U).op ⋙ P ≅ (inducedFunctor U).op ⋙ Q)

/-- An isomorphism between presheaves on a basis identifies their sheafifications. -/
def presheafIso : (presheafToSheaf J (ModuleCat.{u} K)).obj P ≅ (presheafToSheaf J (ModuleCat.{u} K)).obj Q where
  hom := liftToSheafify U hU e.hom
  inv := liftToSheafify U hU e.inv
  hom_inv_id := liftToSheafify_comp U hU _ _ e.hom_inv_id
  inv_hom_id := liftToSheafify_comp U hU _ _ e.inv_hom_id

theorem presheafIso_hom_at (i : ι) :
    (toSheafify J P).app (op (U i)) ≫ (presheafIso U hU e).hom.hom.app (op (U i)) =
      e.hom.app (op i) ≫ (toSheafify J Q).app (op (U i)) :=
  liftToSheafify_at U hU _ i

theorem presheafIso_comm (e' : (inducedFunctor U).op ⋙ P' ≅ (inducedFunctor U).op ⋙ Q')
    (d : P ⟶ P') (δ : Q ⟶ Q')
    (h : ∀ i : ι, e.hom.app (op i) ≫ δ.app (op (U i)) = d.app (op (U i)) ≫ e'.hom.app (op i)) :
    (presheafIso U hU e).hom ≫ (presheafToSheaf J (ModuleCat.{u} K)).map δ = (presheafToSheaf J (ModuleCat.{u} K)).map d ≫ (presheafIso U hU e').hom := by
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ ((presheafToSheaf J (ModuleCat.{u} K)).obj Q').property
  apply TopCat.Sheaf.hom_ext P ((presheafToSheaf J (ModuleCat.{u} K)).obj Q') hU
  intro i
  let O := op (U i)
  have hn (F G : X.Presheaf (ModuleCat.{u} K)) (f : F ⟶ G) :
      (toSheafify J F).app O ≫ ((presheafToSheaf J (ModuleCat.{u} K)).map f).hom.app O = f.app O ≫ (toSheafify J G).app O :=
    (NatTrans.congr_app (toSheafify_naturality J f) O).symm
  change (toSheafify J P).app O ≫ ((presheafIso U hU e).hom.hom.app O ≫ ((presheafToSheaf J (ModuleCat.{u} K)).map δ).hom.app O) =
    (toSheafify J P).app O ≫ (((presheafToSheaf J (ModuleCat.{u} K)).map d).hom.app O ≫ (presheafIso U hU e').hom.hom.app O)
  rw [← Category.assoc, presheafIso_hom_at, Category.assoc, hn, ← Category.assoc, h,
    Category.assoc, ← presheafIso_hom_at, ← Category.assoc, ← hn, Category.assoc]
end Comparison

variable (C D : CochainComplex (X.Presheaf (ModuleCat.{u} K)) ℕ)
    (e : ∀ n, (inducedFunctor U).op ⋙ C.X n ≅ (inducedFunctor U).op ⋙ D.X n)
    (h : ∀ i : ι, ∀ n, (e n).hom.app (op i) ≫ (D.d n (n+1)).app (op (U i)) =
      (C.d n (n+1)).app (op (U i)) ≫ (e (n+1)).hom.app (op i))

/-- A degreewise comparison commuting with the differential on a basis
induces a cochain isomorphism after sheafification. -/
def presheafComplexIso :
    ((presheafToSheaf J (ModuleCat.{u} K)).mapHomologicalComplex (ComplexShape.up ℕ)).obj C ≅
    ((presheafToSheaf J (ModuleCat.{u} K)).mapHomologicalComplex (ComplexShape.up ℕ)).obj D := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => presheafIso U hU (e n)) ?_
  rintro n j rfl
  exact presheafIso_comm U hU (e n) (e (n+1)) _ _ (fun i => h i n)

theorem presheafComplexIso_hom_at (i : ι) (n : ℕ) :
    (toSheafify J (C.X n)).app (op (U i)) ≫
      ((presheafComplexIso U hU C D e h).hom.f n).hom.app (op (U i)) =
        (e n).hom.app (op i) ≫ (toSheafify J (D.X n)).app (op (U i)) :=
  presheafIso_hom_at U hU (e n) i

end
end BinomialPowerSums.BasisSheafification
