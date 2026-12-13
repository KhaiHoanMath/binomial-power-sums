import BinomialPowerSums.KatzOdaConnection
import BinomialPowerSums.DerivedBoundaryExtension

/-! # Invariance under an isomorphism of algebra presheaves

An isomorphism of algebra presheaves identifies the two Katz–Oda
sequences term by term. It therefore preserves exactness and induces
a horizontal isomorphism on de Rham hypercohomology. -/

namespace BinomialPowerSums.ParameterCotangent
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace UniversalExterior
open RelativePeriodAlgebra DerivedBoundary VectorSheafScalars DivisorialLog
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def delayIso {C : Type*} [Category* C] [Abelian C] {A B : CochainComplex C ℕ}
    (e : A ≅ B) : degreeDelay A ≅ degreeDelay B where
  hom := delayMap e.hom
  inv := delayMap e.inv
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact (isZero_zero _).eq_of_src _ _
    | succ n => exact congrArg (fun f => HomologicalComplex.Hom.f f n) e.hom_inv_id
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact (isZero_zero _).eq_of_src _ _
    | succ n => exact congrArg (fun f => HomologicalComplex.Hom.f f n) e.inv_hom_id

variable {T : TopCat.{0}} {V W : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K} (e : V ≅ W)
private abbrev R := restrictVectorSheaves ℚ K T
private abbrev E := algebraPresheafComplexIso e
private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev J := Opens.grothendieckTopology T
private abbrev Sh := presheafToSheaf (J (T := T)) (ModuleCat.{0} ℚ)
private abbrev rel (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) := relativeOverBase (k := ℚ) V
private abbrev resIso (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) := relativeOverBaseIso (k := ℚ) V
private abbrev absIso := algebraPresheafComplexIso (Functor.isoWhiskerRight e (lowerAlgebras ℚ K))
private abbrev relIso : rel V ≅ rel W :=
  resIso V ≪≫ (R.mapHomologicalComplex (.up ℕ)).mapIso (E e) ≪≫ (resIso W).symm

private theorem relIso_f (q : ℕ) :
    (relIso e).hom.f q = Sh.map (Functor.whiskerRight (Functor.whiskerRight e.hom (formFunctor K q)) res) := by
  apply (cancel_mono ((resIso W).hom.f q)).mp
  have h : (relIso e).hom ≫ (resIso W).hom =
      (resIso V).hom ≫ (R.mapHomologicalComplex (.up ℕ)).map (E e).hom := by
    simp only [relIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [← HomologicalComplex.comp_f, h, HomologicalComplex.comp_f]
  exact ((sheafComposeNatTrans J res (sheafificationAdjunction J (ModuleCat K))
    (sheafificationAdjunction J (ModuleCat ℚ))).naturality
      (Functor.whiskerRight e.hom (formFunctor K q))).symm

private abbrev dzP (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) (q : ℕ) :=
  Functor.whiskerLeft V (wedgeDzNat q)
private abbrev projP (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) (q : ℕ) :=
  Functor.whiskerLeft V (baseProjectionNat (k := ℚ) q)
private abbrev absP (q : ℕ) :=
  Functor.whiskerRight (Functor.whiskerRight e.hom (lowerAlgebras ℚ K)) (formFunctor ℚ q)

/-- Transporting the coefficient algebras identifies the exact sequences. -/
def katzOdaSequenceIso : katzOdaSequence V ≅ katzOdaSequence W := by
  refine ShortComplex.isoMk (delayIso (relIso e)) (absIso e) (relIso e) ?_ ?_
  · apply HomologicalComplex.hom_ext
    intro q
    cases q with
    | zero => exact (isZero_zero _).eq_of_src _ _
    | succ q =>
      change (relIso e).hom.f q ≫ Sh.map (dzP W q) = Sh.map (dzP V q) ≫ Sh.map (absP e (q+1))
      rw [relIso_f, ← Sh.map_comp, ← Sh.map_comp]
      apply congrArg Sh.map
      apply NatTrans.ext
      funext U
      exact (wedgeDzNat q).naturality (e.hom.app U)
  · apply HomologicalComplex.hom_ext
    intro q
    change Sh.map (absP e q) ≫ Sh.map (projP W q) = Sh.map (projP V q) ≫ (relIso e).hom.f q
    rw [relIso_f, ← Sh.map_comp, ← Sh.map_comp]
    apply congrArg Sh.map
    apply NatTrans.ext
    funext U
    exact (baseProjectionNat (k := ℚ) q).naturality (e.hom.app U)

/-- A comparison arising from an algebra-presheaf isomorphism is horizontal. -/
theorem katzOdaConnectionOfExact_iso (hV : (katzOdaSequence V).ShortExact)
    (hW : (katzOdaSequence W).ShortExact) (q : ℤ) :
    (katzOdaConnectionOfExact hV q).Horizontal (katzOdaConnectionOfExact hW q)
      ((hyperFunctor K T q).map (E e).hom).hom := by
  refine katzOdaConnectionOfExact_horizontal hV hW (katzOdaSequenceIso e).hom (fun _ => rfl) q _ ?_
  let m := (R.mapHomologicalComplex (.up ℕ)).map (E e).hom
  have hn : res.map ((hyperFunctor K T q).map (E e).hom) ≫
      (restrictHyperIso ℚ K T q (fromAlgebraPresheaf W)).hom =
      (restrictHyperIso ℚ K T q (fromAlgebraPresheaf V)).hom ≫ (hyperFunctor ℚ T q).map m :=
    (hypercohomologyRestriction ℚ K T q).hom.naturality (E e).hom
  have hr : (resIso V).inv ≫ (relIso e).hom = m ≫ (resIso W).inv := by
    simp only [relIso, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
    rfl
  change res.map _ ≫ (restrictHyperIso ℚ K T q (fromAlgebraPresheaf W)).hom ≫
    (hyperFunctor ℚ T q).map (resIso W).inv =
    ((restrictHyperIso ℚ K T q (fromAlgebraPresheaf V)).hom ≫
      (hyperFunctor ℚ T q).map (resIso V).inv) ≫ (hyperFunctor ℚ T q).map (relIso e).hom
  rw [← Category.assoc, hn, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hr]

end
end BinomialPowerSums.ParameterCotangent
