import BinomialPowerSums.ClosedStratumForms
import BinomialPowerSums.VectorSheafFamily

/-! # The family of de Rham complexes of closed strata

The direct image of each stratum's de Rham complex is formed separately.
The product on X can be computed on sections. Empty intersections
contribute zero to these products, in every exterior degree.
-/

namespace BinomialPowerSums.ClosedForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite UniversalExterior
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (p : X ⟶ Spec (.of K))
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

/-- An empty chart has zero sections in all exterior degrees. -/
theorem sections_subsingleton (I : X.IdealSheafData) (V : X.affineOpens)
    (h : Subsingleton (stratum p I V.1)) (q : ℕ) :
    Subsingleton (sections p I V.1 q) := by
  have : IsIso (unit p I V.1 q) :=
    isIso_toSheafify_exterior_affine _ (V.2.preimage I.subschemeι) q
  have : Subsingleton (⋀[stratum p I V.1]^q Ω[stratum p I V.1⁄K]) :=
    Module.subsingleton (stratum p I V.1) _
  have : Subsingleton ↑((formPresheaf (SchemeForms.regularAlgebras (I.subschemeι ≫ p)) q).obj
      (op (I.subschemeι ⁻¹ᵁ V.1))) := this
  exact (ConcreteCategory.bijective_of_isIso (unit p I V.1 q)).2.subsingleton

variable {ι : Type u} (I : ι → X.IdealSheafData)

/-- The product of the ordinary direct images of the de Rham complexes. -/
abbrev familyComplex :=
  VectorSheafFamily.complex (fun i => directComplex p (I i))

/-- A projection onto the complex of a chosen stratum. -/
abbrev familyProjection (i : ι) : familyComplex p I ⟶ directComplex p (I i) :=
  VectorSheafFamily.projection _ i

/-- This family has the universal property of the categorical product. -/
def familyLimit : IsLimit (Fan.mk (familyComplex p I) (familyProjection p I)) :=
  VectorSheafFamily.productLimit (fun i => directComplex p (I i))

abbrev familySections (V : X.Opens) (q : ℕ) :=
  ((familyComplex p I).X q).obj.obj (op V)

abbrev familyD (V : X.Opens) (q : ℕ) :=
  ((familyComplex p I).d q (q+1)).hom.app (op V)

abbrev familyRestrict {V W : X.Opens} (a : W ⟶ V) (q : ℕ) :=
  ((familyComplex p I).X q).obj.map a.op

theorem familyD_apply (V : X.Opens) (q : ℕ) (x : familySections p I V q) (i : ι) :
    (familyD p I V q x) i = sectionsD p (I i) V q (x i) := by
  unfold familyD familyComplex
  rw [VectorSheafFamily.complex_d]
  rfl

theorem familyRestrict_apply {V W : X.Opens} (a : W ⟶ V) (q : ℕ)
    (x : familySections p I V q) (i : ι) :
    (familyRestrict p I a q x) i = restrict p (I i) a q (x i) := rfl

end
end BinomialPowerSums.ClosedForms
