import BinomialPowerSums.HypercohomologyLeibniz

/-! # A mapping cone formula for the connecting endomorphism

A short exact sequence with shifted kernel gives an endomorphism on
hypercohomology. Both arrows in the roof representing this endomorphism
are maps of bounded-below complexes. Naturality for these two arrows
suffices to compare the endomorphisms under a change of spaces.
-/

namespace BinomialPowerSums.BoundaryCone
open CategoryTheory CategoryTheory.Limits CochainComplex HypercohomologyExact
noncomputable section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
set_option backward.isDefEq.respectTransparency false

abbrev emb := ComplexShape.embeddingUpNat
abbrev extend (A : CochainComplex C ℕ) : CochainComplex.Plus C :=
  ⟨A.extend emb, ⟨0, inferInstance⟩⟩

variable (S : ShortComplex (CochainComplex C ℕ))

/-- The mapping cone of the first arrow is bounded below. -/
abbrev cone : CochainComplex.Plus C :=
  ⟨mappingCone (HomologicalComplex.extendMap S.f emb), ⟨-1,
    isStrictlyGE_mappingCone (HomologicalComplex.extendMap S.f emb) 0 0 (-1)⟩⟩

/-- The quasi-isomorphism from the cone to the quotient. -/
def projection : cone S ⟶ extend S.X₃ :=
  ObjectProperty.homMk (mappingCone.descShortComplex (S.map (emb.extendFunctor C)))

variable {S}
variable (hS : S.ShortExact) (e : (S.X₁.extend emb)⟦(1:ℤ)⟧ ≅ S.X₃.extend emb)

/-- The second map from the cone, obtained by projecting to the shifted
kernel and identifying it with the quotient. -/
def leg : cone S ⟶ extend S.X₃ :=
  ObjectProperty.homMk ((mappingCone.triangle (HomologicalComplex.extendMap S.f emb)).mor₃ ≫ e.hom)

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
variable (F : C ⥤ D) [F.Additive] (q : ℤ)

abbrev cohom := DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙
  DerivedCategory.Plus.homologyFunctor D q

include hS in
theorem isIso_projection : IsIso ((cohom F q).map (projection S)) := by
  have h : IsIso (DerivedCategory.Plus.Q.map (projection S)) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff (projection S).hom).mpr
      (mappingCone.quasiIso_descShortComplex (extend_shortExact hS))
  exact (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q).map_isIso
    (DerivedCategory.Plus.Q.map (projection S))

omit [EnoughInjectives C] in
theorem projection_boundaryObject :
    DerivedCategory.Plus.Q.map (projection S) ≫ boundaryObject hS e =
      DerivedCategory.Plus.Q.map (leg (S := S) e) := by
  let I := DerivedCategory.Plus.ι (C := C)
  let Q := DerivedCategory.Q (C := C)
  let V := S.map (emb.extendFunctor C)
  let a : I.obj (DerivedCategory.Plus.Q.obj (cone S)) ≅ Q.obj (mappingCone V.f) :=
    (DerivedCategory.quotientCompQhIso C).app _
  apply I.map_injective
  apply (cancel_mono (realizationIso S.X₃).hom).mp
  rw [I.map_comp, Category.assoc, boundaryObject_realization, ← Category.assoc]
  have hp : I.map (DerivedCategory.Plus.Q.map (projection S)) ≫ (realizationIso S.X₃).hom =
      a.hom ≫ Q.map (mappingCone.descShortComplex V) :=
    DerivedCategory.quotientCompQhIso_hom_naturality _
  have he : I.map (DerivedCategory.Plus.Q.map (leg (S := S) e)) ≫ (realizationIso S.X₃).hom =
      a.hom ≫ Q.map ((mappingCone.triangle V.f).mor₃ ≫ e.hom) :=
    DerivedCategory.quotientCompQhIso_hom_naturality _
  rw [hp, he, Category.assoc, Q.map_comp]
  change a.hom ≫ Q.map (mappingCone.descShortComplex V) ≫
    DerivedCategory.triangleOfSESδ (extend_shortExact hS) ≫
    (Q.commShiftIso (1:ℤ)).inv.app _ ≫ Q.map e.hom = _
  rw [DerivedCategory.descShortComplex_triangleOfSESδ_assoc]
  erw [Iso.hom_inv_id_app_assoc]

/-- The boundary is given by its two explicit maps on bounded-below
complexes, so it can be compared using ordinary naturality. -/
@[reassoc] theorem projection_boundary :
    (cohom F q).map (projection S) ≫ boundary F q hS e = (cohom F q).map (leg (S := S) e) := by
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q
  change H.map (DerivedCategory.Plus.Q.map (projection S)) ≫
    H.map (connectingδ hS) ≫ H.map (identifyShift e).hom = H.map (DerivedCategory.Plus.Q.map (leg (S := S) e))
  rw [← H.map_comp, ← H.map_comp, ← boundaryObject, projection_boundaryObject]

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] [EnoughInjectives B]
variable {T : ShortComplex (CochainComplex B ℕ)} (hT : T.ShortExact)
  (e' : (T.X₁.extend emb)⟦(1:ℤ)⟧ ≅ T.X₃.extend emb)
  (G : B ⥤ D) [G.Additive] (r : ℤ)
  (L : CochainComplex.Plus C ⥤ CochainComplex.Plus B)
  (α : L ⋙ cohom G r ⟶ cohom F q)

/-- Compare boundaries using maps between the two roofs. This requires
neither exactness of L on every sequence nor that α be invertible. -/
theorem compare (f : extend T.X₃ ⟶ L.obj (extend S.X₃))
    (k : cone T ⟶ L.obj (cone S))
    (hp : projection T ≫ f = k ≫ L.map (projection S))
    (he : leg (S := T) e' ≫ f = k ≫ L.map (leg (S := S) e)) :
    boundary G r hT e' ≫ (cohom G r).map f ≫ α.app (extend S.X₃) =
      ((cohom G r).map f ≫ α.app (extend S.X₃)) ≫ boundary F q hS e := by
  let H := cohom G r
  have := isIso_projection hT G r
  have aux (a : cone S ⟶ extend S.X₃) (b : cone T ⟶ extend T.X₃)
      (hb : b ≫ f = k ≫ L.map a) :
      H.map b ≫ H.map f ≫ α.app (extend S.X₃) =
        H.map k ≫ α.app (cone S) ≫ (cohom F q).map a := by
    rw [← H.map_comp_assoc, hb, H.map_comp, Category.assoc]
    exact congrArg (H.map k ≫ ·) (α.naturality a)
  apply (cancel_epi (H.map (projection T))).mp
  rw [← Category.assoc (H.map (projection T)) (boundary G r hT e'),
    projection_boundary hT e' G r, aux _ _ he, ← Category.assoc (H.map (projection T)), aux _ _ hp,
    Category.assoc, Category.assoc, projection_boundary hS e F q]

end
end BinomialPowerSums.BoundaryCone
