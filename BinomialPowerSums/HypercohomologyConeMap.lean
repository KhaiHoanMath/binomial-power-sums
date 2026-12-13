import BinomialPowerSums.HypercohomologyCone

/-! # Direct transport of connecting maps through an additive functor

A map from a second short exact sequence to the image of the first,
together with agreement of the two shifted-kernel identifications, gives
a map of the roofs computing the two connecting endomorphisms. We use
the canonical comparison of mapping cones under additive functors.
-/

namespace BinomialPowerSums.BoundaryCone
open CategoryTheory CategoryTheory.Limits CochainComplex HypercohomologyExact
noncomputable section
variable {C B D : Type*} [Category* C] [Category* B] [Category* D]
  [Abelian C] [Abelian B] [Abelian D]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Cones
variable (L : C ⥤ B) [L.Additive] {S : ShortComplex (CochainComplex C ℤ)}
  {T : ShortComplex (CochainComplex B ℤ)}

private def mapCone (φ : T ⟶ S.map (L.mapHomologicalComplex (.up ℤ))) : mappingCone T.f ⟶ ((L.mapHomologicalComplex (.up ℤ))).obj (mappingCone S.f) :=
  mappingCone.map T.f (S.map (L.mapHomologicalComplex (.up ℤ))).f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫
    (mappingCone.mapHomologicalComplexIso S.f L).inv

private theorem mapCone_projection (φ : T ⟶ S.map (L.mapHomologicalComplex (.up ℤ))) :
    mappingCone.descShortComplex T ≫ φ.τ₃ =
      mapCone L φ ≫ ((L.mapHomologicalComplex (.up ℤ))).map (mappingCone.descShortComplex S) := by
  rw [mapCone, Category.assoc, ← mappingCone.mapHomologicalComplexIso_hom_descShortComplex,
    Iso.inv_hom_id_assoc, mappingCone.descShortComplex_naturality]

private theorem mapCone_leg (φ : T ⟶ S.map (L.mapHomologicalComplex (.up ℤ))) (e : S.X₁⟦(1:ℤ)⟧ ≅ S.X₃) (e' : T.X₁⟦(1:ℤ)⟧ ≅ T.X₃)
    (he : e'.hom ≫ φ.τ₃ = φ.τ₁⟦(1:ℤ)⟧' ≫ (((L.mapHomologicalComplex (.up ℤ))).commShiftIso (1:ℤ)).inv.app S.X₁ ≫ ((L.mapHomologicalComplex (.up ℤ))).map e.hom) :
    ((mappingCone.triangle T.f).mor₃ ≫ e'.hom) ≫ φ.τ₃ =
      mapCone L φ ≫ ((L.mapHomologicalComplex (.up ℤ))).map ((mappingCone.triangle S.f).mor₃ ≫ e.hom) := by
  have hc : (mappingCone.triangle T.f).mor₃ ≫ φ.τ₁⟦(1:ℤ)⟧' =
      mappingCone.map T.f (S.map (L.mapHomologicalComplex (.up ℤ))).f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫
        (mappingCone.triangle (((L.mapHomologicalComplex (.up ℤ))).map S.f)).mor₃ :=
    (mappingCone.triangleMap T.f (S.map (L.mapHomologicalComplex (.up ℤ))).f φ.τ₁ φ.τ₂ φ.comm₁₂.symm).comm₃
  rw [Category.assoc, he, ← Category.assoc, hc, mapCone, Category.assoc, Category.assoc,
    ((L.mapHomologicalComplex (.up ℤ))).map_comp]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← mappingCone.map_δ,
    Category.assoc, Iso.hom_inv_id_app_assoc]

end Cones

variable [HasDerivedCategory C] [HasDerivedCategory B] [HasDerivedCategory D]
  [EnoughInjectives C] [EnoughInjectives B]
variable {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact)
  (e : (S.X₁.extend emb)⟦(1:ℤ)⟧ ≅ S.X₃.extend emb)
  (F : C ⥤ D) [F.Additive] (q : ℤ)
  {T : ShortComplex (CochainComplex B ℕ)} (hT : T.ShortExact)
  (e' : (T.X₁.extend emb)⟦(1:ℤ)⟧ ≅ T.X₃.extend emb)
  (G : B ⥤ D) [G.Additive] (r : ℤ)
  (L : C ⥤ B) [L.Additive] (α : L.mapCochainComplexPlus ⋙ cohom G r ⟶ cohom F q)

/-- A map of extended sequences gives a map of cohomology commuting with
the connecting endomorphism. -/
theorem compare_map
    (φ : T.map (emb.extendFunctor B) ⟶ (S.map (emb.extendFunctor C)).map (L.mapHomologicalComplex (.up ℤ)))
    (he : e'.hom ≫ φ.τ₃ = φ.τ₁⟦(1:ℤ)⟧' ≫
      (((L.mapHomologicalComplex (.up ℤ))).commShiftIso (1:ℤ)).inv.app (S.X₁.extend emb) ≫ ((L.mapHomologicalComplex (.up ℤ))).map e.hom) :
    let f : extend T.X₃ ⟶ L.mapCochainComplexPlus.obj (extend S.X₃) := ObjectProperty.homMk φ.τ₃
    boundary G r hT e' ≫ (cohom G r).map f ≫ α.app (extend S.X₃) =
      ((cohom G r).map f ≫ α.app (extend S.X₃)) ≫ boundary F q hS e := by
  intro f
  exact compare hS e F q hT e' G r L.mapCochainComplexPlus α f
    (ObjectProperty.homMk (mapCone L φ))
    (ObjectProperty.hom_ext _ (mapCone_projection L φ))
    (ObjectProperty.hom_ext _ (mapCone_leg L φ e e' he))

end
end BinomialPowerSums.BoundaryCone
