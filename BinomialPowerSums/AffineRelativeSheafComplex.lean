import BinomialPowerSums.AffineRelativeSheaf
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.Forget

/-! # The relative coordinate complex as a complex of sheaves

The exterior derivative acts on sheaves of vector spaces over the base field.
It commutes with restriction to every open. Taking global sections recovers
the relative coordinate complex of the affine torus–cube chart.
-/

namespace BinomialPowerSums.AffineRegular

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite TopCat
open RelativeTopDeRham

noncomputable section

universe u
variable {A K : Type u} [CommRing A] [Field K] [Algebra K A] {d c k : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of a regular section at a point preserves the base field. -/
def valueAtAlg {U : Opens (PrimeSpectrum.Top A)} (p : U) : Sections U →ₐ[K] LocalRingAt p.1 :=
  { valueAt p with commutes' := fun _ => rfl }

/-- Restriction of regular functions as a homomorphism of algebras over the base. -/
def restrictAlg {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) : Sections U →ₐ[K] Sections V :=
  { ((Spec.structureSheaf A).obj.map i.op).hom with commutes' := fun _ => rfl }

/-- The module of regular coefficient arrays satisfying the stalkwise face conditions. -/
def sectionModule (K : Type u) [Field K] [Algebra K A] (normal : Fin c → Fin d) (x : Fin c → A)
    (k : ℕ) (U : Opens (PrimeSpectrum.Top A)) : Submodule K (CoordinateForm d k (Sections U)) where
  carrier := {w | ∀ p : U, (fun s => valueAt p (w s)) ∈
    relativeCoordinateForms K normal (fun j => algebraMap A (LocalRingAt p.1) (x j)) k}
  zero_mem' p := (relativeCoordinateForms K ..).zero_mem
  add_mem' hf hg p := (relativeCoordinateForms K ..).add_mem (hf p) (hg p)
  smul_mem' a w hw p := by
    have hh := (relativeCoordinateForms K ..).smul_mem a (hw p)
    convert hh using 1
    funext s
    exact (valueAtAlg (K := K) p).toLinearMap.map_smul a (w s)

/-- Reordering point and wedge evaluations identifies regular coefficient arrays with
the underlying sheaf of relative forms. -/
def sectionModuleEquiv (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ)
    (U : Opens (PrimeSpectrum.Top A)) :
    sectionModule K normal x k U ≃ RelativeSections normal x k U where
  toFun w := ⟨fun p s => valueAt p (w.1 s), fun s => (w.1 s).2, fun p s j hm => by
    simpa only [map_mul, map_sub, map_one] using w.2 p s j hm⟩
  invFun w := ⟨coefficient w, fun p s j hm => by
    have h := w.2.2 p s j hm
    rw [map_mul, map_sub, map_one] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restrictions act coefficientwise and preserve the face ideals at every point. -/
def moduleRestriction (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ)
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) :
    sectionModule K normal x k U →ₗ[K] sectionModule K normal x k V where
  toFun w := ⟨fun s => restrictAlg (K := K) i (w.1 s), fun p => w.2 (i p)⟩
  map_add' f g := Subtype.ext <| funext fun s => map_add (restrictAlg (K := K) i) (f.1 s) (g.1 s)
  map_smul' a f := Subtype.ext <| funext fun s => (restrictAlg (K := K) i).toLinearMap.map_smul a (f.1 s)

/-- The presheaf of vector spaces associated to relative forms. -/
def formPresheaf (K : Type u) [Field K] [Algebra K A] (normal : Fin c → Fin d)
    (x : Fin c → A) (k : ℕ) : TopCat.Presheaf (ModuleCat.{u} K) (PrimeSpectrum.Top A) where
  obj U := ModuleCat.of K (sectionModule K normal x k U.unop)
  map i := ModuleCat.ofHom (moduleRestriction normal x k i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Relative forms define a sheaf of vector spaces on the affine spectrum. -/
def formSheaf (K : Type u) [Field K] [Algebra K A] (normal : Fin c → Fin d)
    (x : Fin c → A) (k : ℕ) : CategoryTheory.Sheaf (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (ModuleCat.{u} K) := by
  let F := formPresheaf K normal x k
  let e : (F ⋙ forget (ModuleCat K)) ≅ (relativeFormSheaf normal x k).obj :=
    NatIso.ofComponents (fun U => (sectionModuleEquiv (K := K) normal x k U.unop).toIso)
      (fun _ => rfl)
  exact ⟨F, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget _) F).mpr
    (TopCat.Presheaf.isSheaf_of_iso e.symm (relativeFormSheaf normal x k).property)⟩

/-- Exterior differential as a linear map on the sections of any open. -/
def moduleD (D : Fin d → Derivation K A A) (normal : Fin c → Fin d) (x : Fin c → A)
    (ht : ∀ i j, i ≠ normal j → D i (x j) = 0) (k : ℕ) (U : Opens (PrimeSpectrum.Top A)) :
    sectionModule K normal x k U →ₗ[K] sectionModule K normal x (k+1) U where
  toFun w := (sectionModuleEquiv normal x (k+1) U).symm
    (relativeSectionD D normal x ht ((sectionModuleEquiv normal x k U) w))
  map_add' v w := Subtype.ext (map_add (coordinateD (fun i => sectionDerivationOver (D i) U)) v.1 w.1)
  map_smul' a w := Subtype.ext (map_smul (coordinateD (fun i => sectionDerivationOver (D i) U)) a w.1)

/-- The exterior differential is a morphism of sheaves of vector spaces. -/
def sheafD (D : Fin d → Derivation K A A) (normal : Fin c → Fin d) (x : Fin c → A)
    (ht : ∀ i j, i ≠ normal j → D i (x j) = 0) (k : ℕ) :
    formSheaf K normal x k ⟶ formSheaf K normal x (k+1) := by
  refine ⟨{ app := fun U => ModuleCat.ofHom (moduleD D normal x ht k U.unop)
            naturality := fun U V i => ?_ }⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext s
  exact (coordinateD_map (restrictAlg (K := K) i.unop).toRingHom
    (fun j => sectionDerivationOver (D j) U.unop) (fun j => sectionDerivationOver (D j) V.unop)
    (fun j => sectionDerivationOver_res (D j) i.unop) w.1 s).symm

/-- The de Rham complex of relative sheaves attached to the commuting frame. -/
def sheafComplex (D : Fin d → Derivation K A A) (hD : ∀ i j, Function.Commute (D i) (D j))
    (normal : Fin c → Fin d) (x : Fin c → A) (ht : ∀ i j, i ≠ normal j → D i (x j) = 0) :
    CochainComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (ModuleCat.{u} K)) ℕ :=
  CochainComplex.of (formSheaf K normal x) (sheafD D normal x ht) fun k => by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact coordinateD_squared _ (fun i j => sectionDerivationOver_commute _ _ (hD i j) U.unop) w.1

/-- The comparison on global sections is linear over the base field. -/
def globalLinearEquiv (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ) :
    relativeCoordinateForms K normal x k ≃ₗ[K] sectionModule K normal x k ⊤ where
  __ := (globalEquiv normal x k).trans (sectionModuleEquiv normal x k ⊤).symm
  map_add' v w := Subtype.ext <| funext fun s => map_add (algebraMap A (Sections ⊤)) (v.1 s) (w.1 s)
  map_smul' a w := Subtype.ext <| funext fun s => by
    change algebraMap A (Sections ⊤) (a • w.1 s) = a • algebraMap A _ (w.1 s)
    simp only [Algebra.smul_def, map_mul]
    rfl

/-- Global sections on the affine spectrum, applied degree by degree to complexes. -/
abbrev globalSectionsFunctor (K : Type u) [Field K] (A : Type u) [CommRing A] :=
  (CategoryTheory.sheafSections (Opens.grothendieckTopology (PrimeSpectrum.Top A))
    (ModuleCat.{u} K)).obj (op ⊤)

instance : (globalSectionsFunctor K A).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The affine algebraic complex in a commuting frame, with the relative face conditions. -/
def algebraComplex (D : Fin d → Derivation K A A) (hD : ∀ i j, Function.Commute (D i) (D j))
    (normal : Fin c → Fin d) (x : Fin c → A) (ht : ∀ i j, i ≠ normal j → D i (x j) = 0) :
    CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of K (relativeCoordinateForms K normal x k))
    (fun k => ModuleCat.ofHom (relativeCoordinateD D normal x ht k)) fun _ =>
    ModuleCat.hom_ext (LinearMap.ext (relativeCoordinateD_squared D hD normal x ht))

/-- The coordinate complex is isomorphic to the complex of global sections
of relative forms. This statement is about ordinary global sections. -/
def globalComplexIso (D : Fin d → Derivation K A A) (hD : ∀ i j, Function.Commute (D i) (D j))
    (normal : Fin c → Fin d) (x : Fin c → A) (ht : ∀ i j, i ≠ normal j → D i (x j) = 0) :
    algebraComplex D hD normal x ht ≅
      ((globalSectionsFunctor K A).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (sheafComplex D hD normal x ht) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun k =>
    (globalLinearEquiv (K := K) normal x k).toModuleIso) ?_
  rintro i j rfl
  simp only [algebraComplex, sheafComplex, CochainComplex.of_d, Functor.mapHomologicalComplex_obj_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  exact congrArg (sectionModuleEquiv (K := K) normal x (i+1) ⊤).symm
    (globalEquiv_differential D normal x ht w).symm

/-- The comparison for the actual torus–cube chart, in any order of the coordinates. -/
def chartGlobalComplexIso {t c d : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d) :=
  globalComplexIso
    (fun i => RelativePeriodAlgebra.fiberDerivative (polarPolynomial B) (e.symm i))
    (fun _ _ => RelativePeriodAlgebra.fiber_fiber_commute _ _ _)
    (fun j => e (.inr j)) (fun j => coordinate B (.inr j)) (frame_tangent_coordinate B e)

end
end BinomialPowerSums.AffineRegular
