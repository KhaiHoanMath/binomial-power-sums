import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! # A natural comparison between the kernel and the homotopy fibre

For a short complex A → B → C, the cone of the morphism B → Cone(A → B)
maps naturally to both A[1] and Cone(B → C). The first map is a homotopy
equivalence. If the short complex is short exact, the second is a
quasi-isomorphism. This supplies a chain-level comparison, with no choice of
degreewise splittings.
-/

namespace BinomialPowerSums.CechConeComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CochainComplex
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- A map between ordinary cochain mapping cones is a quasi-isomorphism
whenever it is induced by a square of quasi-isomorphisms. -/
theorem quasiIso_coneMap {A B A' B' : CochainComplex C ℤ} (f : A ⟶ B) (g : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g) (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (mappingCone.map f g a b h) := by
  let φ := DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap f g a b h)
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _).mp
  exact isIso₃_of_isIso₁₂ φ (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished g)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso a).mpr ha) ((DerivedCategory.isIso_Q_map_iff_quasiIso b).mpr hb)

variable (S : ShortComplex (CochainComplex C ℤ))

/-- The iterated cone occurring in the canonical comparison. -/
abbrev rotationCone := mappingCone (mappingCone.inr S.f)

/-- Projection from the iterated cone to the shifted first term. -/
def toShift : rotationCone S ⟶ S.X₁⟦(1 : ℤ)⟧ := (mappingCone.rotateHomotopyEquiv S.f).inv

/-- Projection from the iterated cone to the cone of the second morphism. -/
def toCone : rotationCone S ⟶ mappingCone S.g :=
  mappingCone.map _ _ (𝟙 _) (mappingCone.descShortComplex S) (by simp)

theorem quasiIso_toShift : QuasiIso (toShift S) := (mappingCone.rotateHomotopyEquiv S.f).quasiIso_inv

theorem quasiIso_toCone (hS : S.ShortExact) : QuasiIso (toCone S) :=
  quasiIso_coneMap _ _ _ _ _ inferInstance (mappingCone.quasiIso_descShortComplex hS)

variable {S} {T : ShortComplex (CochainComplex C ℤ)} (k : S ⟶ T)

/-- The map of the iterated cones induced by a morphism of short complexes. -/
def rotationMap : rotationCone S ⟶ rotationCone T :=
  mappingCone.map _ _ k.τ₂ (mappingCone.map _ _ k.τ₁ k.τ₂ k.comm₁₂.symm)
    ((mappingCone.triangleMap _ _ k.τ₁ k.τ₂ k.comm₁₂.symm).comm₂)

/-- The right-hand comparison commutes with a morphism of short complexes. -/
theorem toCone_naturality :
    rotationMap k ≫ toCone T = toCone S ≫ mappingCone.map _ _ k.τ₂ k.τ₃ k.comm₂₃.symm := by
  unfold rotationMap toCone
  rw [← mappingCone.map_comp, ← mappingCone.map_comp, Category.comp_id, Category.id_comp,
    mappingCone.descShortComplex_naturality k]

/-- The left-hand comparison commutes with a morphism of short complexes. -/
theorem toShift_naturality : rotationMap k ≫ toShift T = toShift S ≫ k.τ₁⟦(1 : ℤ)⟧' := by
  have h := (mappingCone.triangleMap _ _ k.τ₁ k.τ₂ k.comm₁₂.symm).comm₃
  change mappingCone.map _ _ _ _ _ ≫ mappingCone.desc _ 0 (mappingCone.triangle T.f).mor₃ _ =
    mappingCone.desc _ 0 (mappingCone.triangle S.f).mor₃ _ ≫ _
  ext n
  apply mappingCone.ext_from _ (n+1) n rfl
  · simp [mappingCone.map]
  · simpa [mappingCone.map, ← HomologicalComplex.comp_f] using congrArg (fun m ↦ m.f n) h

end
end BinomialPowerSums.CechConeComparison
