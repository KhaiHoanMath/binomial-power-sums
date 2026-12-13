import BinomialPowerSums.HypercohomologyExact
import BinomialPowerSums.RightDegreeDelay

/-! # Functorial connecting maps on hypercohomology

We apply a cohomology functor to the connecting arrow of the distinguished
triangle of a short exact sequence. When its first term is the signed
right shift of the last one, undoing the shift gives a natural endomorphism
in every degree. -/

namespace BinomialPowerSums.HypercohomologyExact
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
set_option backward.isDefEq.respectTransparency false
private abbrev emb := ComplexShape.embeddingUpNat
private abbrev I := DerivedCategory.Plus.ι (C := C)
private abbrev L := nonnegativeQ C
private abbrev Q := DerivedCategory.Q (C := C)

variable {S T : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact) (hT : T.ShortExact)
  (φ : S ⟶ T)

@[reassoc] theorem realizationIso_hom_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    I.map (L.map f) ≫ (realizationIso Y).hom =
      (realizationIso X).hom ≫ Q.map (HomologicalComplex.extendMap f emb) :=
  DerivedCategory.quotientCompQhIso_hom_naturality (HomologicalComplex.extendMap f emb)

@[reassoc] theorem realizationIso_inv_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    Q.map (HomologicalComplex.extendMap f emb) ≫ (realizationIso Y).inv =
      (realizationIso X).inv ≫ I.map (L.map f) :=
  DerivedCategory.quotientCompQhIso_inv_naturality (HomologicalComplex.extendMap f emb)

@[reassoc] theorem connectingδ_realization :
    I.map (connectingδ hS) =
      (realizationIso S.X₃).hom ≫ DerivedCategory.triangleOfSESδ (extend_shortExact hS) ≫
        (realizationIso S.X₁).inv⟦(1 : ℤ)⟧' ≫ (I.commShiftIso (1 : ℤ)).inv.app _ := by
  exact I.map_preimage _

/-- Naturality of the canonical connecting arrow in the bounded-below
derived category for an arbitrary map of short exact sequences. -/
@[reassoc] theorem connectingδ_naturality :
    connectingδ hS ≫ (L.map φ.τ₁)⟦(1 : ℤ)⟧' = L.map φ.τ₃ ≫ connectingδ hT := by
  apply I.map_injective
  rw [I.map_comp, I.map_comp, connectingδ_realization, connectingδ_realization,
    Category.assoc, Category.assoc, Category.assoc,
    ← Functor.commShiftIso_inv_naturality, ← Functor.map_comp_assoc,
    ← realizationIso_inv_naturality, Functor.map_comp, Category.assoc,
    ← Category.assoc (DerivedCategory.triangleOfSESδ _)]
  have hn := DerivedCategory.triangleOfSESδ_naturality (extend_shortExact hS)
    (extend_shortExact hT) ((emb.extendFunctor C).mapShortComplex.map φ)
  erw [hn, realizationIso_hom_naturality_assoc]
  simp only [Category.assoc]
  rfl

/-- The cochain-level identification of a shifted term with a new
nonnegative complex, viewed in the bounded-below derived category. -/
def identifyShift {X Y : CochainComplex C ℕ}
    (e : (X.extend emb)⟦(1 : ℤ)⟧ ≅ Y.extend emb) :
    (L.obj X)⟦(1 : ℤ)⟧ ≅ L.obj Y :=
  I.preimageIso ((I.commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (realizationIso X) ≪≫
    ((Q.commShiftIso (1 : ℤ)).app _).symm ≪≫ Q.mapIso e ≪≫ (realizationIso Y).symm)

@[reassoc] theorem identifyShift_realization {X Y : CochainComplex C ℕ}
    (e : (X.extend emb)⟦(1 : ℤ)⟧ ≅ Y.extend emb) :
    I.map (identifyShift e).hom = (I.commShiftIso (1 : ℤ)).hom.app (L.obj X) ≫
      (realizationIso X).hom⟦(1 : ℤ)⟧' ≫ (Q.commShiftIso (1 : ℤ)).inv.app (X.extend emb) ≫
      Q.map e.hom ≫ (realizationIso Y).inv := by
  rw [identifyShift, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

/-- Compatibility of shifted identifications is preserved by localization. -/
@[reassoc] theorem identifyShift_naturality {X Y X' Y' : CochainComplex C ℕ}
    (e : (X.extend emb)⟦(1 : ℤ)⟧ ≅ Y.extend emb)
    (e' : (X'.extend emb)⟦(1 : ℤ)⟧ ≅ Y'.extend emb) (a : X ⟶ X') (b : Y ⟶ Y')
    (h : (HomologicalComplex.extendMap a emb)⟦(1 : ℤ)⟧' ≫ e'.hom =
      e.hom ≫ HomologicalComplex.extendMap b emb) :
    (L.map a)⟦(1 : ℤ)⟧' ≫ (identifyShift e').hom = (identifyShift e).hom ≫ L.map b := by
  apply I.map_injective
  rw [I.map_comp, I.map_comp, identifyShift_realization, identifyShift_realization,
    Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp_assoc,
    realizationIso_hom_naturality, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_inv_naturality_assoc, ← Q.map_comp_assoc, h, Q.map_comp, Category.assoc,
    realizationIso_inv_naturality]
  simp only [Category.assoc]

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] (q : ℤ)

private abbrev H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q

/-- The hypercohomological connecting morphism. Its target uses the
cohomological shift of the first term inside the derived category. -/
def connect (hS : S.ShortExact) : (derivedGroup F q).obj S.X₃ ⟶ (H F q).obj ((L.obj S.X₁)⟦(1 : ℤ)⟧) :=
  (H F q).map (connectingδ hS)

@[reassoc] theorem connect_naturality :
    connect F q hS ≫ (H F q).map ((L.map φ.τ₁)⟦(1 : ℤ)⟧') =
      (derivedGroup F q).map φ.τ₃ ≫ connect F q hT := by
  exact ((H F q).map_comp _ _).symm.trans
    ((congrArg (H F q).map (connectingδ_naturality hS hT φ)).trans ((H F q).map_comp _ _))


/-- If the shifted kernel is identified with the quotient, the connecting
map is an endomorphism of the hypercohomology of the quotient. -/
def boundary (hS : S.ShortExact)
    (e : (S.X₁.extend emb)⟦(1 : ℤ)⟧ ≅ S.X₃.extend emb) :
    (derivedGroup F q).obj S.X₃ ⟶ (derivedGroup F q).obj S.X₃ :=
  connect F q hS ≫ (H F q).map (identifyShift e).hom

/-- Naturality of the connecting endomorphism for any compatible map
of short exact sequences. -/
@[reassoc] theorem boundary_naturality
    (e : (S.X₁.extend emb)⟦(1 : ℤ)⟧ ≅ S.X₃.extend emb)
    (e' : (T.X₁.extend emb)⟦(1 : ℤ)⟧ ≅ T.X₃.extend emb)
    (h : (HomologicalComplex.extendMap φ.τ₁ emb)⟦(1 : ℤ)⟧' ≫ e'.hom =
      e.hom ≫ HomologicalComplex.extendMap φ.τ₃ emb) :
    boundary F q hS e ≫ (derivedGroup F q).map φ.τ₃ =
      (derivedGroup F q).map φ.τ₃ ≫ boundary F q hT e' := by
  change (connect F q hS ≫ (H F q).map _) ≫ (H F q).map (L.map φ.τ₃) = _
  rw [Category.assoc, ← Functor.map_comp, ← identifyShift_naturality e e' φ.τ₁ φ.τ₃ h,
    Functor.map_comp, ← Category.assoc, connect_naturality hS hT φ, Category.assoc]
  rfl

end
end BinomialPowerSums.HypercohomologyExact

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
set_option backward.isDefEq.respectTransparency false
private abbrev emb := ComplexShape.embeddingUpNat

/-- A map of shifted terms given in positive degrees by the unshifted
cochain map commutes with the canonical cancellation of the two shifts. -/
theorem shiftDelayIso_naturality {X Y : CochainComplex C ℕ}
    (a : degreeDelay X ⟶ degreeDelay Y) (b : X ⟶ Y)
    (h : ∀ n, a.f (n+1) = b.f n) :
    (HomologicalComplex.extendMap a emb)⟦(1 : ℤ)⟧' ≫ (shiftDelayIso Y).hom =
      (shiftDelayIso X).hom ≫ HomologicalComplex.extendMap b emb := by
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | negSucc n =>
    exact (Y.isZero_extend_X emb _ (fun i => by change (i : ℤ) ≠ _; omega)).eq_of_tgt _ _
  | ofNat n =>
    change (HomologicalComplex.extendMap a emb).f (emb.f (n+1)) ≫
        ((degreeDelay Y).extendXIso emb (i := n+1) rfl).hom ≫
        (Y.extendXIso emb (i := n) rfl).inv =
      (((degreeDelay X).extendXIso emb (i := n+1) rfl).hom ≫
        (X.extendXIso emb (i := n) rfl).inv) ≫
        (HomologicalComplex.extendMap b emb).f (emb.f n)
    rw [HomologicalComplex.extendMap_f a emb (i := n+1) rfl,
      HomologicalComplex.extendMap_f b emb (i := n) rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h n]

end
end BinomialPowerSums.UniversalExterior
