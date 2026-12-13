import BinomialPowerSums.DivisorialGraded
import BinomialPowerSums.DivisorialAffineForms
import BinomialPowerSums.BasisPresheafComplexIso

/-! # The logarithmic complex computed directly in rings of sections

For an algebra presheaf and an open U, use the ring map of sections
on V to sections on V ∩ U. The optional bound is either a fixed pole
weight or the full logarithmic lattice in every degree. This model works
over both fields of the absolute-relative comparison.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior LogBoundary
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
    (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{u} K) (U : Opens X)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 450000

/-- The complement intersection as an endofunctor on the opposite of opens. -/
abbrev meetFunctor := (Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor).op

abbrev restrictionArrow (V : (Opens X)ᵒᵖ) : V ⟶ (meetFunctor U).obj V :=
  (homOfLE ((Opens.functor_map_eq_inf U V.unop).le.trans inf_le_left)).op

abbrev rho (V : (Opens X)ᵒᵖ) := (R.map (restrictionArrow U V)).hom

theorem rho_naturality {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) :
    (rho R U W).comp (R.map i).hom =
      (R.map ((meetFunctor U).map i)).hom.comp (rho R U V) := by
  change (R.map i ≫ R.map (restrictionArrow U W)).hom =
    (R.map (restrictionArrow U V) ≫ R.map ((meetFunctor U).map i)).hom
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- No bound means that all n slots may be logarithmic. -/
abbrev bound (b : Option ℕ) (n : ℕ) := b.getD n

theorem next_bound (b : Option ℕ) (n : ℕ) : bound b n ≤ bound b (n+1) := by
  cases b <;> simp [bound]

variable (b : Option ℕ)

abbrev term (n : ℕ) (V : (Opens X)ᵒᵖ) := ringWeight (rho R U V) n (bound b n)

private abbrev ambient (n : ℕ) := (meetFunctor U) ⋙ formPresheaf R n
private abbrev ambientD (n : ℕ) := Functor.whiskerLeft (meetFunctor U) (presheafDifferential R n)

theorem mem_restrict (n : ℕ) {V W : (Opens X)ᵒᵖ} (i : V ⟶ W)
    (x : term R U b n V) : (ambient R U n).map i x.1 ∈ term R U b n W :=
  ringWeight_pullback _ _ _ _ (rho_naturality R U i) _ _ x.2

theorem mem_d (n : ℕ) (V : (Opens X)ᵒᵖ) (x : term R U b n V) :
    (ambientD R U n).app V x.1 ∈ term R U b (n+1) V := by
  let A := R.obj V
  let S := R.obj ((meetFunctor U).obj V)
  let f := rho R U V
  let : Algebra A S := f.toRingHom.toAlgebra
  let : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let v := fun c : {a : A // IsUnit (f a)} => c.property.unit
  exact ringWeight_mono f (n+1) (next_bound b n)
    (universalD_weight (A:=A) v n (bound b n) x.2)

/-- Presheaf of weighted ring forms on punctured intersections. -/
def presheaf (n : ℕ) : X.Presheaf (ModuleCat.{u} K) where
  obj V := ModuleCat.of K (term R U b n V)
  map {V W} i := ModuleCat.ofHom <|
    (((ambient R U n).map i).hom.comp (term R U b n V).subtype).codRestrict _
      (mem_restrict R U b n i)
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun g : (ambient R U n).obj V ⟶ _ => g x.1)
      ((ambient R U n).map_id V))
  map_comp {V W T} i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun g : (ambient R U n).obj V ⟶ _ => g x.1)
      ((ambient R U n).map_comp i j))

/-- The de Rham differential preserves the chosen weight bound. -/
def differential (n : ℕ) : presheaf R U b n ⟶ presheaf R U b (n+1) where
  app V := ModuleCat.ofHom <| (((ambientD R U n).app V).hom.comp
    (term R U b n V).subtype).codRestrict _ (mem_d R U b n V)
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : (ambient R U n).obj V ⟶ _ => f x.val)
      ((ambientD R U n).naturality i)

theorem differential_squared (n : ℕ) :
    differential R U b n ≫ differential R U b (n+1) = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f : formPresheaf R n ⟶ formPresheaf R (n+2) =>
    f.app ((meetFunctor U).obj V) x.val) (presheafDifferential_squared R n)

/-- The logarithmic complex defined using the algebra presheaf on each open. -/
def complex := CochainComplex.of (presheaf R U b) (differential R U b)
    (differential_squared R U b)

theorem complex_d (n : ℕ) :
    (complex R U b).d n (n+1) = differential R U b n := by apply CochainComplex.of_d

abbrev sh (K : Type u) [Field K] (X : TopCat.{u}) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).mapHomologicalComplex
    (ComplexShape.up ℕ)

/-- Sheafify the ring model term by term. -/
def sheafComplex := (sh K X).obj (complex R U b)

theorem sheafComplex_d (n : ℕ) : (sheafComplex R U b).d n (n+1) =
    GeneratedFormSheaf.sheafify.map (differential R U b n) := by
  exact congrArg (GeneratedFormSheaf.sheafify (K := K) (X := X)).map (complex_d R U b n)

/-- Increasing the weight up to saturation in each degree. -/
def Below (a b : Option ℕ) : Prop := ∀ n, min n (bound a n) ≤ bound b n

theorem below_full : Below b none := fun n => min_le_left n _
theorem below_weight {v w : ℕ} (h : v ≤ w) : Below (some v) (some w) :=
  fun n => (min_le_right n v).trans h

variable {b} {c : Option ℕ} (h : Below b c)

include h in
theorem term_mono (n : ℕ) (V : (Opens X)ᵒᵖ) : term R U b n V ≤ term R U c n V := by
  rcases min_le_iff.mp (h n) with hn|hw
  · exact (ringWeight_le_degree _ n _).trans (ringWeight_mono _ n hn)
  · exact ringWeight_mono _ n hw

/-- The presheaf inclusions under increase of weight. -/
def step (n : ℕ) : presheaf R U b n ⟶ presheaf R U c n where
  app V := ModuleCat.ofHom (Submodule.inclusion (term_mono R U h n V))
  naturality _ _ _ := rfl

/-- Inclusions on the logarithmic complexes. -/
def increase : complex R U b ⟶ complex R U c :=
  CochainComplex.ofHom (step R U h) fun n => by
    rw [complex_d, complex_d]
    rfl

def sheafIncrease : sheafComplex R U b ⟶ sheafComplex R U c :=
  (sh K X).map (increase R U h)

end
end BinomialPowerSums.DivisorialLog.RingComplex
