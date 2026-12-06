import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! # A commutator identity for a connecting morphism

The mapping cone presents the connecting morphism as a fraction. An
endomorphism of that cone can interpolate maps on the two endpoints
whose square with the connecting morphism has a prescribed defect. -/

namespace BinomialPowerSums.ConnectingCommutator
open CategoryTheory CategoryTheory.Limits CochainComplex
noncomputable section
universe w
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
variable {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)
variable (a : S.X₁ ⟶ S.X₁) (b : S.X₃ ⟶ S.X₃) (t : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧)
variable (k : mappingCone S.f ⟶ mappingCone S.f)

/-- A prescribed error term on the cone gives that same term in the
commutator of the actual derived connecting morphism. -/
theorem connecting_commutator
    (hπ : k ≫ mappingCone.descShortComplex S = mappingCone.descShortComplex S ≫ b)
    (hδ : k ≫ (mappingCone.triangle S.f).mor₃ =
      ((mappingCone.triangle S.f).mor₃ ≫ a⟦1⟧' : mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧) +
      (mappingCone.descShortComplex S ≫ t : mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧)) :
    DerivedCategory.Q.map b ≫ DerivedCategory.triangleOfSESδ hS =
      (DerivedCategory.triangleOfSESδ hS ≫ (DerivedCategory.Q.map a)⟦1⟧' :
        DerivedCategory.Q.obj S.X₃ ⟶ (DerivedCategory.Q.obj S.X₁)⟦(1 : ℤ)⟧) +
      (DerivedCategory.Q.map t ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁ :
        DerivedCategory.Q.obj S.X₃ ⟶ (DerivedCategory.Q.obj S.X₁)⟦(1 : ℤ)⟧) := by
  let P := mappingCone.descShortComplex S
  let Q := DerivedCategory.Q (C := C)
  have : QuasiIso P := mappingCone.quasiIso_descShortComplex hS
  have : IsIso (Q.map P) := by dsimp [P,Q]; infer_instance
  apply (cancel_epi (Q.map P)).1
  dsimp only [Q, P]
  rw [Preadditive.comp_add, ← Category.assoc, ← Functor.map_comp, ← hπ,
    Functor.map_comp, Category.assoc, DerivedCategory.descShortComplex_triangleOfSESδ,
    ← Category.assoc, ← Functor.map_comp, hδ, Functor.map_add, Preadditive.add_comp,
    Functor.map_comp, Category.assoc, NatTrans.naturality,
    Functor.map_comp, Category.assoc, ← Category.assoc,
    DerivedCategory.descShortComplex_triangleOfSESδ]
  simp [Q, P, Category.assoc]

end
end BinomialPowerSums.ConnectingCommutator
