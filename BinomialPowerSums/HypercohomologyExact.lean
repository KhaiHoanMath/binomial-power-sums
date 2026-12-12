import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Exactness for bounded-below hypercohomology

For an additive functor out of an abelian category with enough injectives,
cohomology in a fixed degree of its total right derived functor is homological.
The proof passes to bounded-below complexes of injectives, where the
derived-functor unit is invertible. This avoids needing a choice of injective
resolutions compatible with a given short exact sequence. -/

namespace BinomialPowerSums.HypercohomologyExact
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
set_option backward.isDefEq.respectTransparency false

private abbrev inj (C : Type*) [Category* C] [Abelian C] :=
  (InjectiveObject.ι C).mapHomotopyCategoryPlus

omit [HasDerivedCategory C] [EnoughInjectives C] in
private theorem inj_kInjective (K : HomotopyCategory.Plus (InjectiveObject C)) :
    CochainComplex.IsKInjective ((inj C).obj K).obj.as := by
  obtain ⟨K, hK⟩ := K
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have h : CochainComplex.plus _ K := (HomotopyCategory.plus_quotient_obj_iff _).mp hK
  obtain ⟨n, hn⟩ := h
  let L := ((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj K
  have (i : ℤ) : Injective (L.X i) := (K.X i).property
  exact CochainComplex.isKInjective_of_injective L n

omit [EnoughInjectives C] in
/-- Every derived arrow between bounded-below complexes of injectives lifts
to the homotopy category of injectives. -/
theorem inj_full :
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, rfl⟩ := (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
      ((inj C).obj X) ((inj C).obj Y) (inj_kInjective Y)).surjective f
    exact ⟨(inj C).preimage g, congrArg DerivedCategory.Plus.Qh.map ((inj C).map_preimage g)⟩

variable (F : C ⥤ D) [F.Additive]

/-- Cohomology of the total right derived functor is homological in every degree. -/
theorem isHomological (q : ℤ) :
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q).IsHomological := by
  let L := (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let G := (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D q
  have : L.Full := inj_full
  let α := Functor.whiskerLeft (inj C) F.rightDerivedFunctorPlusUnit
  have (X : HomotopyCategory.Plus (InjectiveObject C)) : IsIso (α.app X) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)))
  have : IsIso α := NatIso.isIso_of_isIso_app _
  exact Functor.isHomological_of_localization L _ G
    (Functor.isoWhiskerRight (asIso α).symm (DerivedCategory.Plus.homologyFunctor D q))

private abbrev emb := ComplexShape.embeddingUpNat

omit [HasDerivedCategory C] [EnoughInjectives C] in
/-- Extension by zero to negative degrees preserves short exact sequences. -/
theorem extend_shortExact {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact) :
    (S.map (emb.extendFunctor C)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  cases n with
  | ofNat n =>
    let T := (S.map (emb.extendFunctor C)).map (HomologicalComplex.eval _ (.up ℤ) (Int.ofNat n))
    let V := S.map (HomologicalComplex.eval _ (.up ℕ) n)
    have e : T ≅ V := by
      refine ShortComplex.isoMk (S.X₁.extendXIso emb (i := n) rfl)
        (S.X₂.extendXIso emb (i := n) rfl) (S.X₃.extendXIso emb (i := n) rfl) ?_ ?_
      · change _ ≫ S.f.f n = (HomologicalComplex.extendMap S.f emb).f (emb.f n) ≫ _
        rw [HomologicalComplex.extendMap_f S.f emb (i := n) rfl]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · change _ ≫ S.g.f n = (HomologicalComplex.extendMap S.g emb).f (emb.f n) ≫ _
        rw [HomologicalComplex.extendMap_f S.g emb (i := n) rfl]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ShortComplex.shortExact_of_iso e.symm
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n)
  | negSucc n =>
    have h (i : ℕ) : emb.f i ≠ Int.negSucc n := by change (i : ℤ) ≠ _; omega
    exact ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_isZero_X₂ _ (S.X₂.isZero_extend_X emb _ h))
      ⟨fun _ _ _ => (S.X₁.isZero_extend_X emb _ h).eq_of_tgt _ _⟩
      ⟨fun _ _ _ => (S.X₃.isZero_extend_X emb _ h).eq_of_src _ _⟩

abbrev nonnegativeQ (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] :
    CochainComplex C ℕ ⥤ DerivedCategory.Plus C :=
  (CochainComplex.plus C).lift (emb.extendFunctor C) (fun X =>
    ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (X.extend emb) 0)⟩) ⋙ DerivedCategory.Plus.Q

/-- The bounded-below localization followed by inclusion agrees with
ordinary localization of the extended complex. -/
def realizationIso (X : CochainComplex C ℕ) :
    DerivedCategory.Plus.ι.obj ((nonnegativeQ C).obj X) ≅ DerivedCategory.Q.obj (X.extend emb) :=
  (DerivedCategory.quotientCompQhIso C).app _

/-- The connecting arrow in the bounded-below derived category, obtained
from the canonical mapping-cone triangle. -/
def connectingδ {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact) :
    (nonnegativeQ C).obj S.X₃ ⟶ ((nonnegativeQ C).obj S.X₁)⟦(1 : ℤ)⟧ :=
  let I := DerivedCategory.Plus.ι (C := C)
  I.preimage ((realizationIso S.X₃).hom ≫ DerivedCategory.triangleOfSESδ (extend_shortExact hS) ≫
    (realizationIso S.X₁).inv⟦(1 : ℤ)⟧' ≫ (I.commShiftIso (1 : ℤ)).inv.app _)

omit [EnoughInjectives C] in
/-- The short exact sequence gives a distinguished triangle already in
the bounded-below derived category, with the two prescribed maps. -/
theorem distinguished {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact) :
    Triangle.mk ((nonnegativeQ C).map S.f) ((nonnegativeQ C).map S.g) (connectingδ hS) ∈
      distTriang _ := by
  let I := DerivedCategory.Plus.ι (C := C)
  apply (I.map_distinguished_iff _).mp
  apply isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished (extend_shortExact hS))
  refine Triangle.isoMk _ _ (realizationIso S.X₁) (realizationIso S.X₂) (realizationIso S.X₃)
    (DerivedCategory.quotientCompQhIso_hom_naturality (HomologicalComplex.extendMap S.f emb))
    (DerivedCategory.quotientCompQhIso_hom_naturality (HomologicalComplex.extendMap S.g emb)) ?_
  change (I.map (connectingδ hS) ≫ (I.commShiftIso (1 : ℤ)).hom.app _) ≫
    (realizationIso S.X₁).hom⟦(1 : ℤ)⟧' =
    (realizationIso S.X₃).hom ≫ DerivedCategory.triangleOfSESδ (extend_shortExact hS)
  dsimp only [connectingδ, I]
  rw [Functor.map_preimage]
  simp [Category.assoc]

/-- Cohomology of the right-derived image as a functor on nonnegative complexes. -/
abbrev derivedGroup (q : ℤ) :=
  nonnegativeQ C ⋙ F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q

/-- In each degree the two maps of the short exact sequence give an exact
pair on cohomology of the derived image. -/
theorem exact (q : ℤ) {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact) :
    ∃ h, (ShortComplex.mk ((derivedGroup F q).map S.f) ((derivedGroup F q).map S.g) h).Exact := by
  have := isHomological F q
  have hδ := distinguished hS
  let G := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q
  exact ⟨((shortComplexOfDistTriangle _ hδ).map G).zero, G.map_distinguished_exact _ hδ⟩

end
end BinomialPowerSums.HypercohomologyExact
