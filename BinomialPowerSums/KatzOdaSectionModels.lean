import BinomialPowerSums.KatzOdaSheaves

/-! # Katz–Oda morphisms in a chosen model of absolute forms

Transport both arrows of the canonical Katz–Oda sequence to the actual
absolute forms and to the relative forms with scalars restricted after
sheafification. The resulting sheaf morphisms have explicit evaluations
on the images of ordinary ring forms. -/

namespace BinomialPowerSums.ParameterCotangent
noncomputable section
open CategoryTheory Opposite TopologicalSpace UniversalExterior
local notation "K" => RatFunc ℚ
variable {T : TopCat.{0}} {V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K}
    {W : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} ℚ} (e : W ≅ V ⋙ lowerAlgebras ℚ K)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev J := Opens.grothendieckTopology T
private abbrev relP (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) (q : ℕ) := formPresheaf V q ⋙ res
private abbrev absP (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) (q : ℕ) :=
  formPresheaf (V ⋙ lowerAlgebras ℚ K) q

/-- Projection of the absolute forms, in the chosen absolute model. -/
def modelProject (q : ℕ) :
    (fromAlgebraPresheaf W).X q ⟶ (restrictVectorSheaves ℚ K T).obj ((fromAlgebraPresheaf V).X q) :=
  (algebraPresheafComplexIso e).hom.f q ≫ (katzOdaSequence V).g.f q ≫
    (relativeOverBaseIso (k:=ℚ) V).hom.f q

/-- Insertion of dz in the chosen absolute model. -/
def modelInsert (q : ℕ) :
    (restrictVectorSheaves ℚ K T).obj ((fromAlgebraPresheaf V).X q) ⟶ (fromAlgebraPresheaf W).X (q+1) :=
  (relativeOverBaseIso (k:=ℚ) V).inv.f q ≫ (katzOdaSequence V).f.f (q+1) ≫
    (algebraPresheafComplexIso e).inv.f (q+1)

private theorem relative_unit (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) (q : ℕ) :
    toSheafify J (relP V q) ≫ ((relativeOverBaseIso (k:=ℚ) V).hom.f q).hom =
      Functor.whiskerRight (toSheafify J (formPresheaf V q)) res :=
  sheafComposeNatTrans_fac J res (sheafificationAdjunction J (ModuleCat K))
    (sheafificationAdjunction J (ModuleCat ℚ)) (formPresheaf V q)

private theorem relative_unit_inv (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) (q : ℕ) :
    Functor.whiskerRight (toSheafify J (formPresheaf V q)) res ≫
      ((relativeOverBaseIso (k:=ℚ) V).inv.f q).hom = toSheafify J (relP V q) := by
  rw [← relative_unit]
  let a := relativeOverBaseIso (k:=ℚ) V
  have h : (a.hom.f q).hom ≫ (a.inv.f q).hom = 𝟙 _ :=
    congrArg (fun m : relativeOverBase (k:=ℚ) V ⟶ relativeOverBase (k:=ℚ) V => (m.f q).hom) a.hom_inv_id
  rw [Category.assoc,h]
  exact Category.comp_id _

theorem modelProject_unit (q : ℕ) :
    toSheafify J (formPresheaf W q) ≫ (modelProject e q).hom =
      Functor.whiskerRight e.hom (formFunctor ℚ q) ≫
      Functor.whiskerLeft V (baseProjectionNat (k:=ℚ) q) ≫
      Functor.whiskerRight (toSheafify J (formPresheaf V q)) res := by
  let a := Functor.whiskerRight e.hom (formFunctor ℚ q)
  let b := Functor.whiskerLeft V (baseProjectionNat (k:=ℚ) q)
  let Sh := presheafToSheaf (J (T:=T)) (ModuleCat ℚ)
  change _ ≫ (Sh.map a).hom ≫ (Sh.map b).hom ≫ _ = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc, ← Category.assoc
    (toSheafify _ (absP V q)), ← toSheafify_naturality, Category.assoc]
  erw [relative_unit V q]

theorem modelInsert_unit (q : ℕ) :
    Functor.whiskerRight (toSheafify J (formPresheaf V q)) res ≫ (modelInsert e q).hom =
      Functor.whiskerLeft V (wedgeDzNat q) ≫
      Functor.whiskerRight e.inv (formFunctor ℚ (q+1)) ≫
      toSheafify J (formPresheaf W (q+1)) := by
  let a := Functor.whiskerLeft V (wedgeDzNat q)
  let b := Functor.whiskerRight e.inv (formFunctor ℚ (q+1))
  let Sh := presheafToSheaf (J (T:=T)) (ModuleCat ℚ)
  change _ ≫ ((relativeOverBaseIso (k:=ℚ) V).inv.f q).hom ≫ (Sh.map a).hom ≫ (Sh.map b).hom = _
  rw [← Category.assoc, relative_unit_inv, ← Category.assoc, ← toSheafify_naturality,
    Category.assoc, ← toSheafify_naturality]

end
end BinomialPowerSums.ParameterCotangent
