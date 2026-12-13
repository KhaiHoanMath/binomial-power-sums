import BinomialPowerSums.DivisorialRingScalars
import BinomialPowerSums.VectorPresheafScalars

/-! # Hypercohomology of the relative logarithmic complex

Compare the ℚ-linear relative term of the Katz–Oda sequence with the
underlying ℚ-vector space of logarithmic hypercohomology over ℚ(z).
The comparison respects rational functions and morphisms defined on
the presheaves of forms, including every change of pole bound.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory TopologicalSpace UniversalExterior VectorSheafScalars
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard
variable {X : TopCat.{0}} (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) (U : Opens X)
    (b : Option ℕ)

private abbrev F := restrictSheafifyComplex ℚ K X

/-- Reconcile the explicit complex in the logarithmic sequence with
the same construction as a functor on presheaf complexes. -/
def relativeSheafifyIso : relative R U b ≅ (F (X := X)).obj (complex R U b) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  rintro n j rfl
  erw [Category.id_comp, Category.comp_id, relative_d]
  exact congrArg (fun f => shQ.map (Functor.whiskerRight f res)) (complex_d R U b n)

/-- Restricting scalars after sheafification gives the same relative
complex. -/
def relativeBaseIso :
    relative R U b ≅ ((restrictVectorSheaves.{0,0} ℚ K X).mapHomologicalComplex (.up ℕ)).obj
      (sheafComplex R U b) :=
  relativeSheafifyIso R U b ≪≫ (restrictSheafifyIso ℚ K X).app (complex R U b)

variable (q : ℤ)

/-- On cohomology we obtain the restriction of scalars from ℚ(z). -/
def relativeHyperIso :
    res.obj (hypercohomology (sheafComplex R U b) q) ≅ hypercohomology (relative R U b) q :=
  presheafHyperIso ℚ K X q (complex R U b) ≪≫
    (hyperFunctor ℚ X q).mapIso (relativeSheafifyIso R U b).symm

/-- Factorization via the scalar comparison for sheaf complexes. -/
theorem relativeHyperIso_fac :
    (relativeHyperIso R U b q).hom =
      (restrictHyperIso ℚ K X q (sheafComplex R U b)).hom ≫
        (hyperFunctor ℚ X q).map (relativeBaseIso R U b).inv := by
  rw [relativeBaseIso, Iso.trans_inv, Functor.map_comp, ← Category.assoc]
  rfl

private theorem square {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {M N M' N' : C} {X Y : D} (e : M ≅ M') (e' : N ≅ N')
    (i : X ⟶ H.obj M') (j : Y ⟶ H.obj N') (f : M' ⟶ N') (g : X ⟶ Y)
    (h : g ≫ j = i ≫ H.map f) :
    g ≫ j ≫ H.map e'.inv =
      (i ≫ H.map e.inv) ≫ H.map (e.hom ≫ f ≫ e'.inv) := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← H.map_comp, ← H.map_comp,
    Iso.inv_hom_id_assoc]

section Natural
variable {R U b} {R' : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K} {U' : Opens X} {c : Option ℕ}
    (f : complex R U b ⟶ complex R' U' c)

/-- The map induced on the relative terms by a K-linear map of
presheaf complexes. -/
def relativeMap : relative R U b ⟶ relative R' U' c :=
  (relativeSheafifyIso R U b).hom ≫ (F (X := X)).map f ≫ (relativeSheafifyIso R' U' c).inv

theorem relativeMap_f (n : ℕ) :
    (relativeMap f).f n = shQ.map (Functor.whiskerRight (f.f n) res) := by
  change 𝟙 _ ≫ shQ.map (Functor.whiskerRight (f.f n) res) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Naturality on morphisms of logarithmic complexes. -/
theorem relativeHyperIso_naturality :
    res.map ((hyperFunctor K X q).map ((sh K X).map f)) ≫ (relativeHyperIso R' U' c q).hom =
      (relativeHyperIso R U b q).hom ≫ (hyperFunctor ℚ X q).map (relativeMap f) := by
  let H := hyperFunctor ℚ X q
  have hn : res.map ((hyperFunctor K X q).map ((sh K X).map f)) ≫
      (presheafHyperIso ℚ K X q (complex R' U' c)).hom =
      (presheafHyperIso ℚ K X q (complex R U b)).hom ≫ H.map ((F (X := X)).map f) :=
    (presheafHyperRestriction ℚ K X q).hom.naturality f
  exact square H (relativeSheafifyIso R U b) (relativeSheafifyIso R' U' c)
    (presheafHyperIso ℚ K X q (complex R U b)).hom
    (presheafHyperIso ℚ K X q (complex R' U' c)).hom
    ((F (X := X)).map f) (res.map ((hyperFunctor K X q).map ((sh K X).map f))) hn

end Natural

/-- The same scalar acts on the rational-function field cohomology
and on the relative complex in the exact sequence. -/
theorem relativeHyperIso_scalar (a : K) :
    res.map (a • 𝟙 (hypercohomology (sheafComplex R U b) q)) ≫ (relativeHyperIso R U b q).hom =
      (relativeHyperIso R U b q).hom ≫ (hyperFunctor ℚ X q).map (scalarRelative R U b a) := by
  let H := hyperFunctor ℚ X q
  let A : presheafComplex K X := complex R U b
  let s := a • 𝟙 A
  have hs : relativeMap (R := R) (U := U) (b := b) (R' := R) (U' := U) (c := b) s =
      scalarRelative R U b a := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [relativeMap_f, scalarRelative_f]
    rfl
  have hn : res.map (a • 𝟙 (hypercohomology (sheafComplex R U b) q)) ≫
      (presheafHyperIso ℚ K X q (complex R U b)).hom =
      (presheafHyperIso ℚ K X q (complex R U b)).hom ≫ H.map ((F (X := X)).map s) :=
    presheafHyperIso_scalar ℚ K X q (complex R U b) a
  rw [← hs]
  exact square H (relativeSheafifyIso R U b) (relativeSheafifyIso R U b)
    (presheafHyperIso ℚ K X q (complex R U b)).hom
    (presheafHyperIso ℚ K X q (complex R U b)).hom
    ((F (X := X)).map s) (res.map (a • 𝟙 (hypercohomology (sheafComplex R U b) q))) hn

end
end BinomialPowerSums.DivisorialLog.RingComplex
