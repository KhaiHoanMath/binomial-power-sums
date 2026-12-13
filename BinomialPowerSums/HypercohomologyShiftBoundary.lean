import BinomialPowerSums.HypercohomologyCone
import BinomialPowerSums.HypercohomologyDelay

/-! # The sign in the boundary of a shifted short exact sequence

Shifting a sequence by n multiplies the projection of its mapping cone
onto the shifted kernel by (-1)^n. The signed identification of the
kernel cancels this factor, and the resulting endomorphism of the
quotient shifts without a sign.
-/

namespace BinomialPowerSums.BoundaryCone
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.mappingCone
open CategoryTheory.Preadditive CochainComplex.HomComplex
noncomputable section
variable {C : Type*} [Category* C] [Abelian C]
set_option backward.isDefEq.respectTransparency false
variable (S : ShortComplex (CochainComplex C ℤ)) (n : ℤ)

private theorem desc_component (i : ℤ) :
    (snd S.f).v i i (add_zero i) ≫ S.g.f i = (descShortComplex S).f i := by
  apply ext_from S.f (i+1) i rfl
  · rw [inl_v_snd_v_assoc, zero_comp, inl_v_descShortComplex_f]
  · rw [inr_f_snd_v_assoc, inr_f_descShortComplex_f]


private theorem shift_projection :
    (mappingCone.shiftIso S.f n).hom ≫ descShortComplex (S.map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n)) =
      (descShortComplex S)⟦n⟧' := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f, ← desc_component, CochainComplex.shiftFunctor_map_f',
    ← desc_component]
  change (mappingCone.shiftIso S.f n).hom.f i ≫
    (snd (S.f⟦n⟧')).v i i (add_zero i) ≫ (S.g⟦n⟧').f i = _
  simp only [mappingCone.shiftIso, ← Category.assoc, lift_f_snd_v, Cochain.shift_v',
    CochainComplex.shiftFunctor_map_f']

private theorem shift_delta :
    (mappingCone.shiftIso S.f n).hom ≫ (triangle (S.f⟦n⟧')).mor₃ =
      n.negOnePow • (triangle S.f).mor₃⟦n⟧' ≫ (shiftFunctorComm _ 1 n).hom.app S.X₁ := by
  have h := (mappingCone.shiftTriangleIso S.f n).hom.comm₃
  change (n.negOnePow • (triangle S.f).mor₃⟦n⟧' ≫ (shiftFunctorComm _ 1 n).hom.app S.X₁) ≫
    (𝟙 (S.X₁⟦n⟧))⟦(1:ℤ)⟧' = _ at h
  rw [CategoryTheory.Functor.map_id] at h
  exact h.symm.trans (Category.comp_id _)

/-- The identification of the shifted kernel has one sign from the shift. -/
def signedLeg {A Z : CochainComplex C ℤ} (e : A⟦(1:ℤ)⟧ ≅ Z) :
    (A⟦n⟧)⟦(1:ℤ)⟧ ⟶ Z⟦n⟧ :=
  n.negOnePow • ((shiftFunctorComm _ 1 n).inv.app A ≫ e.hom⟦n⟧')

private theorem shift_leg (e : S.X₁⟦(1:ℤ)⟧ ≅ S.X₃) :
    (mappingCone.shiftIso S.f n).hom ≫ (triangle (S.f⟦n⟧')).mor₃ ≫ signedLeg n e =
      ((triangle S.f).mor₃ ≫ e.hom)⟦n⟧' := by
  rw [← Category.assoc, shift_delta]
  simp only [signedLeg, Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp,
    Iso.hom_inv_id_app_assoc, smul_smul, Int.units_mul_self, one_smul, Functor.map_comp]

variable {T : ShortComplex (CochainComplex C ℤ)} (φ : S.map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⟶ T)
  (e : S.X₁⟦(1:ℤ)⟧ ≅ S.X₃) (e' : T.X₁⟦(1:ℤ)⟧ ≅ T.X₃)
  (he : signedLeg n e ≫ φ.τ₃ = φ.τ₁⟦(1:ℤ)⟧' ≫ e'.hom)

private def shiftConeMap (φ : S.map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⟶ T) : (mappingCone S.f)⟦n⟧ ⟶ mappingCone T.f :=
  (mappingCone.shiftIso S.f n).hom ≫
    mappingCone.map (S.map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n)).f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm

private theorem shiftConeMap_projection :
    (descShortComplex S)⟦n⟧' ≫ φ.τ₃ = shiftConeMap S n φ ≫ descShortComplex T := by
  rw [shiftConeMap, Category.assoc, descShortComplex_naturality, ← Category.assoc, shift_projection]

include he in
private theorem shiftConeMap_leg :
    ((triangle S.f).mor₃ ≫ e.hom)⟦n⟧' ≫ φ.τ₃ =
      shiftConeMap S n φ ≫ (triangle T.f).mor₃ ≫ e'.hom := by
  have h : (triangle (S.f⟦n⟧')).mor₃ ≫ φ.τ₁⟦(1:ℤ)⟧' =
      mappingCone.map (S.map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n)).f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫ (triangle T.f).mor₃ :=
    (mappingCone.triangleMap (S.map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n)).f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm).comm₃
  rw [← shift_leg, Category.assoc, Category.assoc, he, ← Category.assoc _ _ e'.hom,
    h, shiftConeMap, Category.assoc, Category.assoc]

variable [HasDerivedCategory C]

private abbrev Q := DerivedCategory.Q (C := C)

/-- The endomorphism of the quotient computed in the integer-graded
derived category. -/
def realized (hS : S.ShortExact) (e : S.X₁⟦(1:ℤ)⟧ ≅ S.X₃) : Q.obj S.X₃ ⟶ Q.obj S.X₃ :=
  DerivedCategory.triangleOfSESδ hS ≫ (Q.commShiftIso (1:ℤ)).inv.app S.X₁ ≫ Q.map e.hom

private theorem realized_projection (hS : S.ShortExact) :
    Q.map (descShortComplex S) ≫ realized S hS e = Q.map ((triangle S.f).mor₃ ≫ e.hom) := by
  rw [realized, DerivedCategory.descShortComplex_triangleOfSESδ_assoc, Q.map_comp]
  erw [Iso.hom_inv_id_app_assoc]

include he in
/-- A signed map of shifted short exact sequences intertwines the quotient
endomorphisms in the derived category. -/
theorem realized_shift (hS : S.ShortExact) (hT : T.ShortExact) :
    (realized S hS e)⟦n⟧' ≫ (Q.commShiftIso n).inv.app S.X₃ ≫ Q.map φ.τ₃ =
      ((Q.commShiftIso n).inv.app S.X₃ ≫ Q.map φ.τ₃) ≫ realized T hT e' := by
  have := quasiIso_descShortComplex hS
  apply (cancel_epi ((Q.map (descShortComplex S))⟦n⟧')).mp
  rw [← Category.assoc, ← Functor.map_comp, realized_projection,
    Functor.commShiftIso_inv_naturality_assoc, ← Q.map_comp, shiftConeMap_leg S n φ e e' he]
  rw [Category.assoc ((Q.commShiftIso n).inv.app S.X₃), Functor.commShiftIso_inv_naturality_assoc,
    ← Q.map_comp_assoc, shiftConeMap_projection S n φ, Q.map_comp, Q.map_comp_assoc,
    realized_projection T e' hT]
  rfl

end
end BinomialPowerSums.BoundaryCone

/-! # Connecting maps and cohomological shifts

A map from a shifted exact sequence to a second exact sequence induces
a comparison of connecting operators in the correspondingly translated
degrees. The kernel map carries the sign of the cohomological shift.
-/

namespace BinomialPowerSums.BoundaryCone
open CategoryTheory HypercohomologyExact UniversalExterior
noncomputable section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
set_option backward.isDefEq.respectTransparency false

private abbrev I := DerivedCategory.Plus.ι (C := C)
private abbrev L := nonnegativeQ C

/-- A shifted cochain map realized in the bounded-below derived category. -/
def localizeShift {A B : CochainComplex C ℕ} (n : ℤ)
    (f : (A.extend emb)⟦n⟧ ⟶ B.extend emb) : (L.obj A)⟦n⟧ ⟶ L.obj B :=
  I.preimage ((I.commShiftIso n).hom.app (L.obj A) ≫ (realizationIso A).hom⟦n⟧' ≫
    (Q.commShiftIso n).inv.app _ ≫ Q.map f ≫ (realizationIso B).inv)

omit [EnoughInjectives C] in
private theorem localizeShift_fac {A B : CochainComplex C ℕ} (n : ℤ)
    (f : (A.extend emb)⟦n⟧ ⟶ B.extend emb) :
    I.map (localizeShift n f) ≫ (realizationIso B).hom =
      (I.commShiftIso n).hom.app (L.obj A) ≫ (realizationIso A).hom⟦n⟧' ≫
        (Q.commShiftIso n).inv.app _ ≫ Q.map f := by
  rw [localizeShift, I.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {S T : ShortComplex (CochainComplex C ℕ)}
  (hS : S.ShortExact) (hT : T.ShortExact)
  (e : (S.X₁.extend emb)⟦(1:ℤ)⟧ ≅ S.X₃.extend emb)
  (e' : (T.X₁.extend emb)⟦(1:ℤ)⟧ ≅ T.X₃.extend emb)

omit [EnoughInjectives C] in
private theorem realization :
    I.map (boundaryObject hS e) ≫ (realizationIso S.X₃).hom =
      (realizationIso S.X₃).hom ≫ realized _ (extend_shortExact hS) e :=
  boundaryObject_realization hS e

variable (n : ℤ)
  (φ : (S.map (emb.extendFunctor C)).map (shiftFunctor _ n) ⟶ T.map (emb.extendFunctor C))
  (he : signedLeg n e ≫ φ.τ₃ = φ.τ₁⟦(1:ℤ)⟧' ≫ e'.hom)

omit [EnoughInjectives C] in
include he in
theorem boundaryObject_shift :
    (boundaryObject hS e)⟦n⟧' ≫ localizeShift (A := S.X₃) (B := T.X₃) n φ.τ₃ =
      localizeShift (A := S.X₃) (B := T.X₃) n φ.τ₃ ≫ boundaryObject hT e' := by
  let f := localizeShift (A := S.X₃) (B := T.X₃) n φ.τ₃
  have hf : I.map f ≫ (realizationIso T.X₃).hom =
      (I.commShiftIso n).hom.app (L.obj S.X₃) ≫ (realizationIso S.X₃).hom⟦n⟧' ≫
        (Q.commShiftIso n).inv.app _ ≫ Q.map φ.τ₃ :=
    localizeShift_fac (A := S.X₃) (B := T.X₃) n φ.τ₃
  apply I.map_injective
  apply (cancel_mono (realizationIso T.X₃).hom).mp
  rw [I.map_comp, I.map_comp, Category.assoc, Category.assoc, hf, realization hT e',
    ← Category.assoc (I.map f), hf, ← Category.assoc, Functor.commShiftIso_hom_naturality,
    Category.assoc, ← Functor.map_comp_assoc, realization hS e, Functor.map_comp,
    Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (fun a => (I.commShiftIso n).hom.app (L.obj S.X₃) ≫
      (realizationIso S.X₃).hom⟦n⟧' ≫ a)
    (realized_shift (S.map (emb.extendFunctor C)) n φ e e' he
      (extend_shortExact hS) (extend_shortExact hT))

variable (F : C ⥤ D) [F.Additive] (q r : ℤ) (h : n + r = q)

/-- The canonical map on cohomology from a shifted derived arrow. -/
def cohomShift {A B : DerivedCategory.Plus C} (f : A⟦n⟧ ⟶ B) :
    (DerivedCategory.Plus.homologyFunctor D q).obj (F.rightDerivedFunctorPlus.obj A) ⟶
      (DerivedCategory.Plus.homologyFunctor D r).obj (F.rightDerivedFunctorPlus.obj B) :=
  ((DerivedCategory.Plus.homologyFunctor D 0).shiftIso n r q h).inv.app _ ≫
    (DerivedCategory.Plus.homologyFunctor D r).map
      ((derivedShiftIso F A n).hom ≫ F.rightDerivedFunctorPlus.map f)

theorem cohomShift_comm {A B : DerivedCategory.Plus C} (f : A⟦n⟧ ⟶ B)
    (a : A ⟶ A) (b : B ⟶ B) (hf : a⟦n⟧' ≫ f = f ≫ b) :
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q).map a ≫
      cohomShift n F q r h f =
    cohomShift n F q r h f ≫
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D r).map b := by
  let R := F.rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor D r
  let s := (DerivedCategory.Plus.homologyFunctor D 0).shiftIso n r q h
  have hs : (DerivedCategory.Plus.homologyFunctor D q).map (R.map a) ≫ s.inv.app (R.obj A) =
      s.inv.app (R.obj A) ≫ H.map ((R.map a)⟦n⟧') :=
    s.inv.naturality (R.map a)
  have hn : (R.map a)⟦n⟧' ≫ (derivedShiftIso F A n).hom ≫ R.map f =
      ((derivedShiftIso F A n).hom ≫ R.map f) ≫ R.map b := by
    rw [← Category.assoc, derivedShiftIso_naturality, Category.assoc, ← R.map_comp, hf,
      R.map_comp, Category.assoc]
  dsimp only [cohomShift, Functor.comp_map]
  rw [← Category.assoc, hs, Category.assoc, ← H.map_comp, hn, H.map_comp, Category.assoc]

include he in
/-- The connecting endomorphism commutes with shift, provided the
comparison on the kernels incorporates the Koszul sign. -/
theorem boundary_shift :
    let f := localizeShift (A := S.X₃) (B := T.X₃) n φ.τ₃
    boundary F q hS e ≫ cohomShift n F q r h f =
      cohomShift n F q r h f ≫ boundary F r hT e' := by
  intro f
  let H (i : ℤ) := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D i
  have hb (i : ℤ) (U : ShortComplex (CochainComplex C ℕ)) (hu : U.ShortExact)
      (a : (U.X₁.extend emb)⟦(1:ℤ)⟧ ≅ U.X₃.extend emb) :
      boundary F i hu a = (H i).map (boundaryObject hu a) :=
    ((H i).map_comp (connectingδ hu) (identifyShift a).hom).symm
  rw [hb, hb]
  exact cohomShift_comm n F q r h f _ _ (boundaryObject_shift hS hT e e' n φ he)

end
end BinomialPowerSums.BoundaryCone
