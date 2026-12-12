import BinomialPowerSums.VectorSheafDerivedScalars
import BinomialPowerSums.HypercohomologyExact
import BinomialPowerSums.DivisorialHypercohomology

/-! # Hypercohomology over a smaller field

For a nonnegative complex of sheaves of K-vector spaces, we identify
hypercohomology after restriction along k → K with restriction of the
K-vector space of hypercohomology. The comparison is natural for maps
of complexes. In passing to integer gradings we use the canonical natural
isomorphism for extension by zero to negative degrees.
-/

namespace BinomialPowerSums.VectorSheafScalars
open CategoryTheory CategoryTheory.Functor
open DerivedOpenDirectImage UniversalExterior
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

section Extend
private abbrev emb := ComplexShape.embeddingUpNat

/-- Extension by zero to negative degrees as a bounded-below complex. -/
abbrev extendNonnegative (C : Type*) [Category* C] [Abelian C] :=
  (CochainComplex.plus C).lift (emb.extendFunctor C) (fun X =>
    ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (X.extend emb) 0)⟩)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (A : CochainComplex C ℕ)

private abbrev mapComplex := (F.mapHomologicalComplex (.up ℕ)).obj A

private def extendXIso (q : ℤ) :
    ((mapComplex F A).extend emb).X q ≅ F.obj ((A.extend emb).X q) :=
  match q with
  | .ofNat n =>
    (mapComplex F A).extendXIso emb (i := n) rfl ≪≫
      F.mapIso (A.extendXIso emb (i := n) rfl).symm
  | .negSucc n =>
    let h (i : ℕ) : emb.f i ≠ Int.negSucc n := by change (i : ℤ) ≠ _; omega
    ((mapComplex F A).isZero_extend_X emb _ h).iso (F.map_isZero (A.isZero_extend_X emb _ h))

omit [Abelian C] [Abelian D] [F.PreservesZeroMorphisms] in
private theorem extend_square
    {X Y X' Y' : C} {X'' Y'' : D} (a : X' ≅ X) (b : Y' ≅ Y)
    (a' : X'' ≅ F.obj X) (b' : Y'' ≅ F.obj Y) (f : X ⟶ Y) :
    (a'.hom ≫ F.map a.inv) ≫ F.map (a.hom ≫ f ≫ b.inv) =
      (a'.hom ≫ F.map f ≫ b'.inv) ≫ (b'.hom ≫ F.map b.inv) := by
  simp [Category.assoc]

private def extendIso :
    (mapComplex F A).extend emb ≅ (F.mapHomologicalComplex (.up ℤ)).obj (A.extend emb) := by
  refine HomologicalComplex.Hom.isoOfComponents (extendXIso F A) ?_
  rintro i _ rfl
  cases i with
  | negSucc n =>
    apply ((mapComplex F A).isZero_extend_X emb _ (fun i => by change (i : ℤ) ≠ _; omega)).eq_of_src
  | ofNat n =>
    change (((mapComplex F A).extendXIso emb (i := n) rfl).hom ≫
      F.map (A.extendXIso emb (i := n) rfl).inv) ≫ F.map ((A.extend emb).d _ _) =
      ((mapComplex F A).extend emb).d _ _ ≫
        (((mapComplex F A).extendXIso emb (i := n+1) rfl).hom ≫
          F.map (A.extendXIso emb (i := n+1) rfl).inv)
    rw [A.extend_d_eq emb (i := n) (j := n+1) rfl rfl,
      (mapComplex F A).extend_d_eq emb (i := n) (j := n+1) rfl rfl]
    exact extend_square F _ _ _ _ (A.d n (n+1))

/-- A zero-preserving functor commutes with extension by zero to negative
degrees, naturally in the input complex. -/
def mapNonnegativeIso :
    F.mapHomologicalComplex (.up ℕ) ⋙ extendNonnegative D ≅
      extendNonnegative C ⋙ F.mapCochainComplexPlus := by
  refine NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (extendIso F A)) ?_
  intro A B φ
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro q
  cases q with
  | negSucc n =>
    apply ((mapComplex F A).isZero_extend_X emb _ (fun i => by change (i : ℤ) ≠ _; omega)).eq_of_src
  | ofNat n =>
    change (HomologicalComplex.extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ) emb).f (emb.f n) ≫
      (((mapComplex F B).extendXIso emb (i := n) rfl).hom ≫ F.map (B.extendXIso emb (i := n) rfl).inv) =
      (((mapComplex F A).extendXIso emb (i := n) rfl).hom ≫ F.map (A.extendXIso emb (i := n) rfl).inv) ≫
        F.map ((HomologicalComplex.extendMap φ emb).f (emb.f n))
    rw [HomologicalComplex.extendMap_f φ emb (i := n) rfl,
      HomologicalComplex.extendMap_f ((F.mapHomologicalComplex (.up ℕ)).map φ) emb (i := n) rfl]
    exact (extend_square F _ _ _ _ (φ.f n)).symm
end Extend

variable (k K : Type u) [Field k] [Field K] [Algebra k K] (T : TopCat.{u}) (q : ℤ)

/-- The hypercohomology group as a functor of nonnegative complexes. -/
abbrev hyperFunctor := HypercohomologyExact.derivedGroup (sections K T) q

/-- Hypercohomology commutes naturally with scalar restriction. -/
def hypercohomologyRestriction :
    hyperFunctor K T q ⋙
      ModuleCat.restrictScalars.{u} (algebraMap k K) ≅
    (restrictVectorSheaves.{u,u} k K T).mapHomologicalComplex (.up ℕ) ⋙
      hyperFunctor k T q :=
  isoWhiskerLeft (extendNonnegative (Sh K T)) (derivedRestriction k K T q) ≪≫
    isoWhiskerRight (mapNonnegativeIso (restrictVectorSheaves.{u,u} k K T)).symm (derived k T q)

/-- The hypercohomology comparison evaluated on one complex. -/
def restrictHyperIso (A : CochainComplex (Sh K T) ℕ) :
    (ModuleCat.restrictScalars.{u} (algebraMap k K)).obj (DivisorialLog.hypercohomology A q) ≅
    DivisorialLog.hypercohomology
      (((restrictVectorSheaves.{u,u} k K T).mapHomologicalComplex (.up ℕ)).obj A) q :=
  (hypercohomologyRestriction k K T q).app A

end
end BinomialPowerSums.VectorSheafScalars
