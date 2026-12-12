import BinomialPowerSums.HypercohomologyBoundary
import BinomialPowerSums.DerivedBoundaryLeibniz

/-! # Leibniz rule for the hypercohomological connecting map

Transport the mapping-cone commutator across the identification of the
shifted kernel with the quotient. Additivity of cohomology of the total
derived functor then gives the Leibniz identity on hypercohomology. -/

namespace BinomialPowerSums.HypercohomologyExact
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive DerivedBoundary
noncomputable section
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
set_option backward.isDefEq.respectTransparency false
private abbrev emb := ComplexShape.embeddingUpNat
private abbrev I := DerivedCategory.Plus.ι (C := C)
private abbrev L := nonnegativeQ C
private abbrev Q := DerivedCategory.Q (C := C)
private abbrev extend {X Y : CochainComplex C ℕ} (f : X ⟶ Y) := HomologicalComplex.extendMap f emb

variable {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact)
  (e : (S.X₁.extend emb)⟦(1 : ℤ)⟧ ≅ S.X₃.extend emb)

/-- The unshifted boundary, before applying a cohomology functor. -/
def boundaryObject : L.obj S.X₃ ⟶ L.obj S.X₃ := connectingδ hS ≫ (identifyShift e).hom

private abbrev delta : Q.obj (S.X₃.extend emb) ⟶ (Q.obj (S.X₁.extend emb))⟦(1 : ℤ)⟧ :=
  DerivedCategory.triangleOfSESδ (extend_shortExact hS)
private abbrev cancelShift := (Q.commShiftIso (1 : ℤ)).inv.app (S.X₁.extend emb)

@[reassoc] theorem boundaryObject_realization :
    I.map (boundaryObject hS e) ≫ (realizationIso S.X₃).hom =
      (realizationIso S.X₃).hom ≫ delta hS ≫ cancelShift (S := S) ≫ Q.map e.hom := by
  rw [boundaryObject, Functor.map_comp, Category.assoc, identifyShift_realization,
    connectingδ_realization]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {u : S.X₁ ⟶ S.X₁} {v w : S.X₃ ⟶ S.X₃}
    (lift : GradedLift (S.map (emb.extendFunctor C)) (extend u) (extend v) (extend w ≫ e.inv))
    (hu : (extend u)⟦(1 : ℤ)⟧' ≫ e.hom = e.hom ≫ extend v)

include lift hu

private theorem commutator_after_shift :
    Q.map (extend v) ≫ delta hS ≫ cancelShift (S := S) ≫ Q.map e.hom =
      delta hS ≫ cancelShift (S := S) ≫ Q.map e.hom ≫ Q.map (extend v) + Q.map (extend w) := by
  have hm : Q.map (extend v) ≫ delta hS = delta hS ≫ (Q.map (extend u))⟦(1 : ℤ)⟧' +
      (show Q.obj (S.X₃.extend emb) ⟶ (Q.obj (S.X₁.extend emb))⟦(1 : ℤ)⟧ from
        Q.map (extend w ≫ e.inv) ≫ (Q.commShiftIso (1 : ℤ)).hom.app (S.X₁.extend emb)) :=
    lift.commutator (extend_shortExact hS)
  rw [← Category.assoc, hm, add_comp, Category.assoc, Functor.commShiftIso_inv_naturality_assoc,
    ← Functor.map_comp, hu, Functor.map_comp]
  rw [Category.assoc (DerivedCategory.Q.map (extend w ≫ e.inv)), Iso.hom_inv_id_app_assoc,
    ← Q.map_comp (extend w ≫ e.inv) e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The commutator is the specified correction morphism in the
bounded-below derived category, with no remaining shifts. -/
theorem boundaryObject_commutator :
    L.map v ≫ boundaryObject hS e = boundaryObject hS e ≫ L.map v + L.map w := by
  apply I.map_injective
  rw [I.map_add, I.map_comp, I.map_comp]
  apply (cancel_mono (realizationIso S.X₃).hom).mp
  erw [Category.assoc, boundaryObject_realization, realizationIso_hom_naturality_assoc v,
    add_comp, Category.assoc (I.map (boundaryObject hS e)), realizationIso_hom_naturality v,
    boundaryObject_realization_assoc hS e,
    realizationIso_hom_naturality w, ← comp_add]
  exact congrArg ((realizationIso S.X₃).hom ≫ ·) (commutator_after_shift hS e lift hu)

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C]

/-- The Leibniz identity after taking cohomology of the derived image in
any degree. For multiplication by a parameter function, w is multiplication
by its derivative. -/
theorem boundary_leibniz (F : C ⥤ D) [F.Additive] (q : ℤ) :
    (derivedGroup F q).map v ≫ boundary F q hS e =
      boundary F q hS e ≫ (derivedGroup F q).map v + (derivedGroup F q).map w := by
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q
  have : H.IsHomological := isHomological F q
  have hb : boundary F q hS e = H.map (boundaryObject hS e) := (H.map_comp _ _).symm
  rw [hb]
  change H.map (L.map v) ≫ H.map _ = H.map _ ≫ H.map (L.map v) + H.map (L.map w)
  rw [← H.map_comp, ← H.map_comp, boundaryObject_commutator hS e lift hu, H.map_add]

end
end BinomialPowerSums.HypercohomologyExact
