import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Homology.HomologicalComplex

/-! # Products of complexes of vector sheaves on sections

The terms of the residue complex are indexed by the strata of a fixed
codimension. We give the product on sections, so the differential and
restriction maps on such a family are computed component by component.
-/

namespace BinomialPowerSums.VectorSheafFamily
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u}
set_option backward.isDefEq.respectTransparency false

private abbrev Sh := TopCat.Sheaf (ModuleCat.{u} K) X

section Terms
variable (F : ι → Sh (K := K) (X := X))

/-- Sections are families indexed by the given set, without restrictions
on their support. -/
def presheaf : X.Presheaf (ModuleCat.{u} K) where
  obj V := ModuleCat.of K ((i : ι) → (F i).obj.obj V)
  map {V W} a := ModuleCat.ofHom <| LinearMap.pi fun i =>
    ((F i).obj.map a).hom.comp (LinearMap.proj i)
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom ((F i).obj.map_id V) (x i)
  map_comp {V W T} a b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom ((F i).obj.map_comp a b) (x i)

/-- Unique gluing for each factor gives unique gluing of the product. -/
def sheaf : Sh (K := K) (X := X) := by
  refine ⟨presheaf F, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr ?_⟩
  intro A U s hs
  have h (i : ι) : TopCat.Presheaf.IsCompatible (F i).obj U (fun a => s a i) :=
    fun a b => congrFun (hs a b) i
  choose t ht hu using fun i => (F i).existsUnique_gluing U _ (h i)
  refine ⟨t, fun a => funext fun i => ht i a, ?_⟩
  intro z hz
  exact funext fun i => hu i (z i) (fun a => congrFun (hz a) i)

/-- The projection to one factor. -/
def proj (i : ι) : sheaf F ⟶ F i :=
  ⟨{ app := fun _ => ModuleCat.ofHom (LinearMap.proj i)
     naturality := fun _ _ _ => rfl }⟩

theorem hom_ext {G : Sh (K := K) (X := X)} {f g : G ⟶ sheaf F}
    (h : ∀ i, f ≫ proj F i = g ≫ proj F i) : f = g := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  exact congrArg (fun k : G ⟶ F i => k.hom.app V x) (h i)

/-- A family of maps with the same source determines a unique map
into the product. -/
def lift {G : Sh (K := K) (X := X)} (f : ∀ i, G ⟶ F i) : G ⟶ sheaf F := by
  refine ⟨{ app := fun V => ModuleCat.ofHom (LinearMap.pi fun i => ((f i).hom.app V).hom)
            naturality := ?_ }⟩
  intro V W a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  exact ConcreteCategory.congr_hom ((f i).hom.naturality a) x

@[reassoc (attr := simp)]
theorem lift_proj {G : Sh (K := K) (X := X)} (f : ∀ i, G ⟶ F i) (i : ι) :
    lift F f ≫ proj F i = f i := rfl

variable {F} {G : ι → Sh (K := K) (X := X)}

def map (f : ∀ i, F i ⟶ G i) : sheaf F ⟶ sheaf G :=
  lift G (fun i => proj F i ≫ f i)

@[reassoc (attr := simp)]
theorem map_proj (f : ∀ i, F i ⟶ G i) (i : ι) :
    map f ≫ proj G i = proj F i ≫ f i := rfl

end Terms

section Complexes

private abbrev CC := CochainComplex (Sh (K := K) (X := X)) ℕ
variable (F : ι → CC (K := K) (X := X))

/-- The degreewise product complex, with the differential acting
independently on each component. -/
def complex : CC (K := K) (X := X) :=
  CochainComplex.of (fun q => sheaf (fun i => (F i).X q))
    (fun q => map (fun i => (F i).d q (q+1))) (by
      intro q
      apply hom_ext
      intro i
      simp)

theorem complex_d (q : ℕ) :
    (complex F).d q (q+1) = map (fun i => (F i).d q (q+1)) := by
  apply CochainComplex.of_d

/-- Projection to one of the complexes. -/
def projection (i : ι) : complex F ⟶ F i :=
  CochainComplex.ofHom (fun q => proj (fun a => (F a).X q) i) fun q => by
    rw [complex_d, map_proj]

/-- The universal morphism from a family of cochain maps. -/
def assemble {G : CC (K := K) (X := X)} (f : ∀ i, G ⟶ F i) : G ⟶ complex F :=
  CochainComplex.ofHom (fun q => lift (fun i => (F i).X q) (fun i => (f i).f q)) fun q => by
    rw [complex_d]
    apply hom_ext
    intro i
    simp

@[reassoc (attr := simp)]
theorem assemble_projection {G : CC (K := K) (X := X)} (f : ∀ i, G ⟶ F i) (i : ι) :
    assemble F f ≫ projection F i = f i := by
  apply HomologicalComplex.hom_ext
  intro q
  rfl

theorem complex_hom_ext {G : CC (K := K) (X := X)} {a b : G ⟶ complex F}
    (h : ∀ i, a ≫ projection F i = b ≫ projection F i) : a = b := by
  apply HomologicalComplex.hom_ext
  intro q
  apply hom_ext
  intro i
  exact congrArg (fun k : G ⟶ F i => k.f q) (h i)

/-- The explicit complex satisfies the universal property of the
categorical product. -/
def productLimit : IsLimit (Fan.mk (complex F) (projection F)) := by
  refine Fan.IsLimit.mk _ (fun s => assemble F s.proj) ?_ ?_
  · intro s i
    exact assemble_projection F s.proj i
  · intro s m h
    apply complex_hom_ext
    intro i
    exact (h i).trans (assemble_projection F s.proj i).symm

end Complexes
end
end BinomialPowerSums.VectorSheafFamily
