import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # The sheaf of relative differentials and the two-term de Rham complex

For a scheme over a field, form the presheaf of relative Kähler differentials
of its rings of sections. Sheafification gives Ω¹ and the universal derivation
gives a morphism from regular functions to Ω¹ over the base field.
-/

namespace BinomialPowerSums.SchemeForms
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
open scoped AlgebraicGeometry ZeroObject

section Pullback
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]

/-- Pullback of relative differentials along a homomorphism of K-algebras. -/
def pullOne (f : A →ₐ[K] B) : Ω[A⁄K] →ₗ[K] Ω[B⁄K] := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact (KaehlerDifferential.map K K A B).restrictScalars K

@[simp] theorem pullOne_D (f : A →ₐ[K] B) (a : A) :
    pullOne f (KaehlerDifferential.D K A a) = KaehlerDifferential.D K B (f a) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact KaehlerDifferential.map_D K K A B a

@[simp] theorem pullOne_smul (f : A →ₐ[K] B) (a : A) (v : Ω[A⁄K]) :
    pullOne f (a • v) = f a • pullOne f v := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact (KaehlerDifferential.map K K A B).map_smul a v

private theorem inductOne {P : Ω[A⁄K] → Prop} (hd : ∀ a, P (KaehlerDifferential.D K A a))
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ a : A, ∀ x, P x → P (a • x))
    (v : Ω[A⁄K]) : P v := by
  have hv : v ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction (p := fun w _ ↦ P w) ?_ hz (fun x y _ _ ↦ ha x y)
    (fun a x _ ↦ hs a x) hv
  rintro _ ⟨a, rfl⟩
  exact hd a

@[simp] theorem pullOne_id (v : Ω[A⁄K]) : pullOne (AlgHom.id K A) v = v :=
  inductOne (P := fun w ↦ pullOne (AlgHom.id K A) w = w) (by simp) (by simp) (by intro; intros; simp_all) (by intro; intros; simp_all) v

theorem pullOne_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) (v : Ω[A⁄K]) :
    pullOne (g.comp f) v = pullOne g (pullOne f v) :=
  inductOne (P := fun w ↦ pullOne (g.comp f) w = pullOne g (pullOne f w)) (by simp) (by simp) (by intro; intros; simp_all) (by intro; intros; simp_all) v
end Pullback

/-- Relative one-forms, functorially as vector spaces over the base. -/
def omegaFunctor (K : Type u) [Field K] : CommAlgCat.{u} K ⥤ ModuleCat.{u} K where
  obj A := ModuleCat.of K Ω[A⁄K]
  map f := ModuleCat.ofHom (pullOne f.hom)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext (pullOne_id (K := K))
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext (pullOne_comp f.hom g.hom)

/-- The regular functions on each open, with the scalar action obtained
by restriction of global constants. -/
def regularAlgebras {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) :
    ((Opens X)ᵒᵖ ⥤ CommAlgCat.{u} K) := by
  let base := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop
  let s (U : (Opens X)ᵒᵖ) := base ≫ X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  letI (U : (Opens X)ᵒᵖ) : Algebra K (X.presheaf.obj U) := (s U).hom.toAlgebra
  let ρ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) : X.presheaf.obj U →ₐ[K] X.presheaf.obj V :=
    { (X.presheaf.map i).hom with
      commutes' := fun r ↦ by
        change ((s U ≫ X.presheaf.map i).hom r) = (s V).hom r
        have hs : s U ≫ X.presheaf.map i = s V := by
          simp only [s, Category.assoc, ← X.presheaf.map_comp]
          rfl
        exact congrArg (fun m : CommRingCat.of K ⟶ X.presheaf.obj V ↦ m.hom r) hs }
  exact { obj := fun U ↦ CommAlgCat.of K (X.presheaf.obj U)
          map := fun i ↦ CommAlgCat.ofHom (ρ i)
          map_id := fun U ↦ by ext a; exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (X.presheaf.map_id U)) a
          map_comp := fun i j ↦ by ext a; exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (X.presheaf.map_comp i j)) a }

variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))

/-- The presheaf U ↦ Ω¹(Γ(U)/K). -/
abbrev omegaPresheaf := regularAlgebras p ⋙ omegaFunctor K

/-- The presheaf of regular functions considered as vector spaces over K. -/
abbrev functionsPresheaf := regularAlgebras p ⋙ forget₂ (CommAlgCat.{u} K) (AlgCat.{u} K) ⋙ forget₂ (AlgCat.{u} K) (ModuleCat.{u} K)

/-- The universal derivations on opens commute with restriction. -/
def presheafD : functionsPresheaf p ⟶ omegaPresheaf p where
  app U := ModuleCat.ofHom (KaehlerDifferential.D K ((regularAlgebras p).obj U)).toLinearMap
  naturality _ _ i := ModuleCat.hom_ext <| LinearMap.ext fun a ↦ (pullOne_D ((regularAlgebras p).map i).hom a).symm

/-- The relative sheaf of Kähler differentials. -/
abbrev omegaSheaf := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).obj (omegaPresheaf p)
abbrev functionsSheaf := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).obj (functionsPresheaf p)

/-- The sheafified exterior derivative in degree zero. -/
def sheafD : functionsSheaf p ⟶ omegaSheaf p :=
  (presheafToSheaf (Opens.grothendieckTopology X) _).map (presheafD p)

/-- The two-term complex O → Ω¹, in degrees zero and one. -/
def curveTerm : ℕ → CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)
  | 0 => functionsSheaf p
  | 1 => omegaSheaf p
  | _+2 => 0

def curveDifferential : ∀ i, curveTerm p i ⟶ curveTerm p (i+1)
  | 0 => sheafD p
  | _+1 => 0

def curveComplex := CochainComplex.of (curveTerm p) (curveDifferential p)
  (by intro n; cases n <;> simp [curveDifferential])

/-- The presheaf of regular functions over K is already a sheaf: forgetting
the scalar action gives the underlying sheaf of sets of the structure sheaf. -/
theorem functionsPresheaf_isSheaf :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) (functionsPresheaf p) := by
  apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat K))).mpr
  exact (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mp X.sheaf.property

/-- Map a Kähler form over the ring of sections to its sheaf of regular
relative one-forms. -/
def regularize (U : Opens X) :
    (omegaPresheaf p).obj (op U) ⟶ (omegaSheaf p).obj.obj (op U) :=
  (toSheafify (Opens.grothendieckTopology X) (omegaPresheaf p)).app (op U)

theorem regularize_restrict {U V : Opens X} (i : V ⟶ U) :
    (omegaPresheaf p).map i.op ≫ regularize p V =
      regularize p U ≫ (omegaSheaf p).obj.map i.op :=
  (toSheafify (Opens.grothendieckTopology X) (omegaPresheaf p)).naturality i.op

/-- Algebraic differential forms on a cover that agree on pairwise
intersections determine a unique global section of the sheaf of one-forms. -/
theorem existsUnique_globalForm {ι : Type*} (U : ι → Opens X) (hc : ⊤ ≤ iSup U)
    (w : ∀ i, (omegaPresheaf p).obj (op (U i)))
    (hw : ∀ i j, (omegaPresheaf p).map (Opens.infLELeft (U i) (U j)).op (w i) =
      (omegaPresheaf p).map (Opens.infLERight (U i) (U j)).op (w j)) :
    ∃! s : (omegaSheaf p).obj.obj (op ⊤), ∀ i,
      (omegaSheaf p).obj.map (homOfLE (show U i ≤ ⊤ from le_top)).op s = regularize p (U i) (w i) := by
  apply TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X) (omegaSheaf p) U ⊤ _ hc
  intro i j
  let a := Opens.infLELeft (U i) (U j)
  let b := Opens.infLERight (U i) (U j)
  have ha := congrArg ModuleCat.Hom.hom (regularize_restrict p a)
  have hb := congrArg ModuleCat.Hom.hom (regularize_restrict p b)
  calc
    _ = regularize p _ ((omegaPresheaf p).map a.op (w i)) := (LinearMap.congr_fun ha (w i)).symm
    _ = regularize p _ ((omegaPresheaf p).map b.op (w j)) := congrArg _ (hw i j)
    _ = _ := LinearMap.congr_fun hb (w j)

/-- The coordinate homomorphism of an actual affine chart over the base
field, with values in regular sections on its image in X. -/
def chartCoordinates {A : Type u} [CommRing A] [Algebra K A]
    (f : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion f]
    (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    A →ₐ[K] (regularAlgebras p).obj (op (f ''ᵁ ⊤)) := by
  let φ := (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (f.appIso ⊤).inv
  refine { φ.hom with commutes' := fun r ↦ ?_ }
  let res := X.presheaf.map (homOfLE (show f ''ᵁ ⊤ ≤ ⊤ from le_top)).op
  have h : CommRingCat.ofHom (algebraMap K A) ≫ φ =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop) ≫ res := by
    dsimp only [φ]
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← hf, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
    exact congrArg (fun m ↦ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫ m) (f.app_appIso_inv ⊤)
  exact congrArg (fun m : CommRingCat.of K ⟶ _ ↦ m.hom r) h

/-- The coordinates on an affine chart are functorial on affine subcharts:
restricting a section agrees with applying the ring map before taking
coordinates on the smaller chart. -/
theorem chartCoordinates_restrict {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (α : A →ₐ[K] B)
    (f : Spec (CommRingCat.of A) ⟶ X) (d : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion d]
    (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (hd : d ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (hc : Spec.map (CommRingCat.ofHom α.toRingHom) ≫ f = d)
    (i : (d ''ᵁ ⊤) ⟶ (f ''ᵁ ⊤)) :
    (((regularAlgebras p).map i.op).hom).comp (chartCoordinates p f hf) =
      (chartCoordinates p d hd).comp α := by
  let g := Spec.map (CommRingCat.ofHom α.toRingHom)
  have hs : X.presheaf.map i.op ≫ (d.appIso ⊤).hom = (f.appIso ⊤).hom ≫ g.appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    change _ = f.appLE _ _ _ ≫ g.app ⊤
    rw [g.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    subst d <;> rfl
  have hm : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (f.appIso ⊤).inv) ≫ X.presheaf.map i.op =
      CommRingCat.ofHom α.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ (d.appIso ⊤).inv := by
    apply (cancel_mono (d.appIso ⊤).hom).mp
    simp only [Category.assoc, hs, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom α.toRingHom)).symm
  exact AlgHom.ext fun a ↦ congrArg (fun m : CommRingCat.of A ⟶ _ ↦ m.hom a) hm

end
end BinomialPowerSums.SchemeForms
