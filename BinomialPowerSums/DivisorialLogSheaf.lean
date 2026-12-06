import BinomialPowerSums.GeneratedFormSheaf
import BinomialPowerSums.UniversalDeRhamSheaf
import BinomialPowerSums.LogBoundaryEquations
import Mathlib.Topology.Sheaves.Functors

/-! # Divisorial logarithmic forms on a compactification

For an open complement U in a K-scheme X, a local equation is any
regular function which becomes invertible on U. The weight-w generators
are wedges with at most w logarithmic factors. Their restrictions and
differentials generate a subcomplex of the meromorphic de Rham complex.
This construction requires no global choice of equations for the divisor.
-/
namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior GeneratedFormSheaf LogBoundary
open scoped ExteriorAlgebra
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false

/-- The intrinsic local weights for a homomorphism of rings of functions. -/
def ringWeight {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (n w : ℕ) : Submodule K (⋀[B]^n Ω[B⁄K]) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let M := {a : A // IsUnit (f a)}
  exact (weight (K:=K) (A:=A) (fun a : M => a.property.unit) n w).restrictScalars K

theorem ringWeight_mono {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (n : ℕ) {v w : ℕ} (hv : v ≤ w) : ringWeight f n v ≤ ringWeight f n w := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let M := {a : A // IsUnit (f a)}
  change ∀ ⦃x⦄, x ∈ weight (K:=K) (A:=A) (fun a : M => a.property.unit) n v →
    x ∈ weight (K:=K) (A:=A) (fun a : M => a.property.unit) n w
  exact Submodule.span_mono (by rintro _ ⟨a,J,h,h₁,h₂,rfl⟩; exact ⟨a,J,h.trans hv,h₁,h₂,rfl⟩)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)

private abbrev meet : Opens X ⥤ Opens X :=
  Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor

/-- Sections of ambient de Rham forms over the intersection with the complement. -/
abbrev onComplement (n : ℕ) := (meet U).op ⋙ (formSheaf (SchemeForms.regularAlgebras p) n).obj

/-- This presheaf is the direct image of the restricted sheaf: the open
inclusion sends the inverse image of V onto V ∩ U. -/
theorem onComplement_isSheaf (n : ℕ) : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of X)) (onComplement p U n) :=
  ((TopCat.Sheaf.pushforward (ModuleCat.{u} K) U.inclusion').obj
    ((U.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).obj
      (formSheaf (SchemeForms.regularAlgebras p) n))).property

def onComplementD (n : ℕ) : onComplement p U n ⟶ onComplement p U (n+1) :=
  Functor.whiskerLeft (meet U).op (sheafDifferential (SchemeForms.regularAlgebras p) n).hom

private theorem onComplementD_squared (n : ℕ) : onComplementD p U n ≫ onComplementD p U (n+1) = 0 := by
  have h : sheafDifferential (SchemeForms.regularAlgebras p) n ≫
      sheafDifferential (SchemeForms.regularAlgebras p) (n+1) = 0 := by
    rw [sheafDifferential, sheafDifferential, ← Functor.map_comp, presheafDifferential_squared, Functor.map_zero]
  apply NatTrans.ext
  funext V
  exact congrArg (fun m : formSheaf (SchemeForms.regularAlgebras p) n ⟶
      formSheaf (SchemeForms.regularAlgebras p) (n+2) => m.hom.app ((meet U).op.obj V)) h

/-- The section on the punctured open associated to an intrinsic weighted wedge. -/
def generators (w n : ℕ) (V : (Opens X)ᵒᵖ) : Set ((onComplement p U n).obj V) :=
  let i : V ⟶ (meet U).op.obj V := (homOfLE (show (meet U).obj V.unop ≤ V.unop by
    change U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V.unop) ≤ V.unop
    rw [Opens.functor_map_eq_inf]
    exact inf_le_left)).op
  let f := ((SchemeForms.regularAlgebras p).map i).hom
  let η := (toSheafify (Opens.grothendieckTopology X) (formPresheaf (SchemeForms.regularAlgebras p) n)).app ((meet U).op.obj V)
  let A := (SchemeForms.regularAlgebras p).obj ((meet U).op.obj V)
  let send : (⋀[A]^n Ω[A⁄K]) → ((onComplement p U n).obj V) := fun a => η a
  {x | ∃ a : (⋀[A]^n Ω[A⁄K]), a ∈ ringWeight f n w ∧ send a = x}

/-- The weight-w complex of logarithmic sheaves on X constructed from its open complement. -/
def weightComplex (w : ℕ) : CochainComplex (TopCat.Sheaf (ModuleCat.{u} K) X) ℕ :=
  GeneratedFormSheaf.complex (onComplement p U) (onComplementD p U) (generators p U w) (onComplementD_squared p U)

/-- The inclusion of the weight-w logarithmic complex into the forms on the complement. -/
def inclusion (w : ℕ) := GeneratedFormSheaf.inclusionChain (onComplement p U)
  (onComplementD p U) (generators p U w) (onComplementD_squared p U)

theorem inclusion_mono (w n : ℕ) : Mono ((inclusion p U w).f n) :=
  GeneratedFormSheaf.inclusion_mono _ _ _ n

theorem generators_mono {v w : ℕ} (h : v ≤ w) (n V) : generators p U v n V ⊆ generators p U w n V := by
  rintro x ⟨a,ha,rfl⟩
  exact ⟨a,ringWeight_mono _ n h ha,rfl⟩

/-- The inclusions of successive weights commute with the map to punctured forms. -/
def transition {v w : ℕ} (h : v ≤ w) : weightComplex p U v ⟶ weightComplex p U w :=
  filtrationMap _ _ _ _ (generators_mono p U h)

theorem transition_inclusion {v w : ℕ} (h : v ≤ w) :
    transition p U h ≫ inclusion p U w = inclusion p U v :=
  filtrationMap_inclusion _ _ _ _ (generators_mono p U h)

theorem generated_mono {v w : ℕ} (h : v ≤ w) {n V x}
    (hx : Member (onComplement p U) (onComplementD p U) (generators p U v) n V x) :
    Member (onComplement p U) (onComplementD p U) (generators p U w) n V x :=
  monotone _ _ _ (generators_mono p U h) hx
end
end BinomialPowerSums.DivisorialLog
