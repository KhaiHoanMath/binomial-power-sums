import BinomialPowerSums.VectorSheafLinear
import BinomialPowerSums.KatzOdaScalar

/-! # Multiplication on the relative term of the Katz–Oda sequence

The relative term is sheafified after scalar restriction. We compare
its hypercohomology over ℚ with the underlying ℚ-vector space of the
relative hypercohomology over ℚ(z), preserving multiplication by every
rational function.
-/

namespace BinomialPowerSums.ParameterCotangent
noncomputable section
open CategoryTheory Opposite TopologicalSpace UniversalExterior
open DerivedOpenDirectImage VectorSheafScalars DivisorialLog
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard

variable {T : TopCat.{0}} (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K)
private abbrev J (T : TopCat.{0}) := Opens.grothendieckTopology T
private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev R (T : TopCat.{0}) := restrictVectorSheaves.{0,0} ℚ K T
private abbrev rel := relativeOverBase (k := ℚ) V
private abbrev forms := fromAlgebraPresheaf V

private theorem scalarFormsP_sheafify (a : K) (q : ℕ) :
    (presheafToSheaf (J T) (ModuleCat.{0} K)).map (scalarFormsP V a q) =
      a • 𝟙 ((forms V).X q) := by
  apply Sheaf.hom_ext
  change sheafifyMap (J T) (scalarFormsP V a q) = a • 𝟙 (sheafify (J T) (formPresheaf V q))
  apply sheafify_hom_ext (J T) _ _ ((forms V).X q).property
  have hs : scalarFormsP V a q = a • 𝟙 (formPresheaf V q) := by
    apply NatTrans.ext
    funext U
    rfl
  rw [← toSheafify_naturality, hs, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id]

/-- Multiplication by a rational function is respected by the
comparison of relative complexes over the two fields. -/
theorem scalarRelative_iso_hom (a : K) :
    scalarRelative V a ≫ (relativeOverBaseIso (k := ℚ) V).hom =
      (relativeOverBaseIso (k := ℚ) V).hom ≫
        ((R T).mapHomologicalComplex (.up ℕ)).map (a • 𝟙 (forms V)) := by
  have : (J T).PreservesSheafification res := by
    constructor
    intro P Q f h
    change (J T).W (Functor.whiskerRight f res)
    rw [(J T).W_iff_isLocallyBijective] at h ⊢
    refine ⟨⟨fun x y hxy => h.1.equalizerSieve_mem x y hxy⟩,
      ⟨fun y => h.2.imageSieve_mem y⟩⟩
  let e := sheafComposeNatIso (J T) res (sheafificationAdjunction (J T) (ModuleCat K))
    (sheafificationAdjunction (J T) (ModuleCat ℚ))
  apply HomologicalComplex.hom_ext
  intro q
  change (presheafToSheaf (J T) (ModuleCat.{0} ℚ)).map (scalarRelativeP V a q) ≫
      e.hom.app (formPresheaf V q) =
    e.hom.app (formPresheaf V q) ≫ (R T).map (a • 𝟙 ((forms V).X q))
  rw [← scalarFormsP_sheafify]
  exact e.hom.naturality (scalarFormsP V a q)

variable (q : ℤ)

/-- The ℚ-linear identification with the hypercohomology of the
relative term of the Katz–Oda sequence. -/
def relativeHyperIso :
    res.obj (hypercohomology (forms V) q) ≅ hypercohomology (rel V) q :=
  restrictHyperIso ℚ K T q (forms V) ≪≫
    (hyperFunctor ℚ T q).mapIso (relativeOverBaseIso (k := ℚ) V).symm

/-- The endomorphism of the ℚ-vector space induced by multiplication
on the relative complex corresponds to actual scalar multiplication
on relative hypercohomology. -/
theorem relativeHyperIso_scalar (a : K) :
    res.map (a • 𝟙 (hypercohomology (forms V) q)) ≫ (relativeHyperIso V q).hom =
      (relativeHyperIso V q).hom ≫ (hyperFunctor ℚ T q).map (scalarRelative V a) := by
  let e := relativeOverBaseIso (k := ℚ) V
  let m := ((R T).mapHomologicalComplex (.up ℕ)).map (a • 𝟙 (forms V))
  have hm : m ≫ e.inv = e.inv ≫ scalarRelative V a := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, scalarRelative_iso_hom,
      Iso.inv_hom_id_assoc]
  have hn : res.map ((hyperFunctor K T q).map (a • 𝟙 (forms V))) ≫
      (restrictHyperIso ℚ K T q (forms V)).hom =
      (restrictHyperIso ℚ K T q (forms V)).hom ≫ (hyperFunctor ℚ T q).map m :=
    (hypercohomologyRestriction ℚ K T q).hom.naturality (a • 𝟙 (forms V))
  rw [hyperFunctor_map_smul_id] at hn
  change _ ≫ (restrictHyperIso ℚ K T q (forms V)).hom ≫ (hyperFunctor ℚ T q).map e.inv =
    ((restrictHyperIso ℚ K T q (forms V)).hom ≫ (hyperFunctor ℚ T q).map e.inv) ≫ _
  erw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, hm, Functor.map_comp, Category.assoc]

end
end BinomialPowerSums.ParameterCotangent
