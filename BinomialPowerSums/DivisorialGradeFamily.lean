import BinomialPowerSums.DivisorialGraded
import BinomialPowerSums.ClosedStratumFamily
import BinomialPowerSums.IteratedDegreeDelay

/-! # Gluing graded residue isomorphisms

At pole weight k > 0 the first k terms vanish on all opens. A compatible
system of affine residue isomorphisms, with the sign (-1)^k in the exterior
differential, therefore identifies the graded sheaf complex with the
k-fold right shift of the product of the closed-stratum de Rham complexes.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ClosedForms
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (U : Opens X) (w : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 500000

/-- In degree n < w+1 there are no weight w+1 forms modulo weight w. -/
theorem gradeTerm_eq_zero (V : (Opens X)ᵒᵖ) (n : ℕ) (hn : n < w+1)
    (x : gradeTerm p U w n V) : x = 0 := by
  obtain ⟨x⟩ := x
  exact (Submodule.Quotient.mk_eq_zero (lowerTerm p U w n V)).mpr
    (member_le_bound p U x.2 (Nat.le_of_lt_succ hn))

/-- The actual graded sheaf complex vanishes below its pole weight. -/
theorem gradedSheafComplex_isZero (n : ℕ) (hn : n < w+1) :
    IsZero ((gradedSheafComplex p U w).X n) := by
  have h : IsZero (gradePresheaf p U w n) := by
    rw [IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext (gradeTerm_eq_zero p U w V n hn))
  exact (presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{u} K)).map_isZero h

private theorem scaled_section {F G : TopCat.Sheaf (ModuleCat.{u} K) X} (f : F ⟶ G)
    (V : (Opens X)ᵒᵖ) (x : F.obj.obj V) (a : ℤ) :
    (a • f).hom.app V x = a • (f.hom.app V x) := by
  have h : (a • f).hom = a • f.hom :=
    (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{u} K)).map_zsmul
  rw [h, NatTrans.app_zsmul]
  change (a • f.hom.app V).hom x = _
  rw [ModuleCat.hom_zsmul]
  rfl

variable {ι κ : Type u} (I : ι → X.IdealSheafData) (V : κ → Opens X)
    (hV : Opens.IsBasis (Set.range V))
    (e : ∀ i q, gradeTerm p U w (w+1+q) (op (V i)) ≃ₗ[K] familySections p I (V i) q)
    (hr : ∀ i j (a : V j ⟶ V i) q x,
      e j q ((gradePresheaf p U w (w+1+q)).map a.op x) = familyRestrict p I a q (e i q x))
    (hd : ∀ i q x,
      e i (q+1) ((gradeDifferential p U w (w+1+q)).app (op (V i)) x) =
        (-1 : ℤ)^(w+1) • familyD p I (V i) q (e i q x))

private def familyOnBasis (q : ℕ) :
    (inducedFunctor V).op ⋙ gradePresheaf p U w (w+1+q) ≅
      (inducedFunctor V).op ⋙ ((familyComplex p I).X q).obj :=
  NatIso.ofComponents (fun i => (e i.unop q).toModuleIso) (by
    intro i j a
    exact ModuleCat.hom_ext (LinearMap.ext (hr i.unop j.unop ((inducedFunctor V).map a.unop) q)))

/-- The degreewise residue comparison on the whole compactification. -/
def gradeFamilyTermIso (q : ℕ) :
    (gradedSheafComplex p U w).X (w+1+q) ≅ (familyComplex p I).X q :=
  BasisSheafification.iso V hV _ _ (familyOnBasis p U w I V e hr q)

/-- On original representatives over a basis open the glued isomorphism
is the prescribed residue map. -/
theorem gradeFamilyTermIso_at (i : κ) (q : ℕ) (x) :
    (gradeFamilyTermIso p U w I V hV e hr q).hom.hom.app (op (V i))
      ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
        (gradePresheaf p U w (w+1+q))).app (op (V i)) x) = e i q x :=
  ConcreteCategory.congr_hom (BasisSheafification.liftBasis_at V hV _ _
    (familyOnBasis p U w I V e hr q) i) x

include hd in
theorem gradeFamilyTermIso_d (q : ℕ) :
    (gradeFamilyTermIso p U w I V hV e hr q).hom ≫
        ((-1 : ℤ)^(w+1) • (familyComplex p I).d q (q+1)) =
      (gradedSheafComplex p U w).d (w+1+q) (w+1+(q+1)) ≫
        (gradeFamilyTermIso p U w I V hV e hr (q+1)).hom := by
  let J := Opens.grothendieckTopology (TopCat.of X)
  have hg : (gradedSheafComplex p U w).d (w+1+q) (w+1+(q+1)) =
      (presheafToSheaf J _).map (gradeDifferential p U w (w+1+q)) :=
    congrArg (presheafToSheaf J (ModuleCat.{u} K)).map (gradeComplex_d p U w (w+1+q))
  rw [hg]
  apply BasisSheafification.liftBasis_comm V hV _ _ (familyOnBasis p U w I V e hr q)
    (familyOnBasis p U w I V e hr (q+1))
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (scaled_section ((familyComplex p I).d q (q+1)) (op (V i)) (e i q x)
    ((-1 : ℤ)^(w+1))).trans (hd i q x).symm

/-- Gluing compatible residue maps gives the shifted family complex,
with no further hypotheses in the initial zero degrees. -/
def gradeFamilyIso :
    gradedSheafComplex p U w ≅ iteratedDelay (familyComplex p I) (w+1) :=
  isoIteratedDelay _ _ _ (gradedSheafComplex_isZero p U w)
    (gradeFamilyTermIso p U w I V hV e hr) (gradeFamilyTermIso_d p U w I V hV e hr hd)

end
end BinomialPowerSums.DivisorialLog
