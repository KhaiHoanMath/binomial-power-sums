import StacksFrontier.RingTheory.DeRham.Basic
import BinomialPowerSums.SplitExteriorPullback
import BinomialPowerSums.RelativeKaehlerSheaf

/-! # The full sheafified relative de Rham complex

For any scheme over a field K, form the presheaf of exterior Kähler powers
of its section rings with the unrestricted ring differential. Restriction
is the pullback of Kähler forms along a homomorphism of section rings.
Sheafification gives the relative de Rham complex in every degree. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra ZeroObject
noncomputable section
universe u
variable {K A B C : Type u} [Field K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]
set_option backward.isDefEq.respectTransparency false

private abbrev genWedge {k : ℕ} (v : Fin k → A) : ⋀[A]^k Ω[A⁄K] :=
  exteriorPower.ιMulti A k fun i => D K A (v i)

private theorem universal_generator {k : ℕ} (a : A) (v : Fin k → A) :
    deRhamDifferential (A := K) k (a • genWedge (K := K) v) = genWedge (K := K) (Fin.cons a v) := by
  simpa only [Fin.cons_zero, Fin.cons_succ] using deRhamDifferential_smul_ιMulti_D (A := K) k (Fin.cons a v)

/-- Pullback on all exterior powers along a homomorphism of K-algebras. -/
def pullForm (f : A →ₐ[K] B) (k : ℕ) : (⋀[A]^k Ω[A⁄K]) →ₗ[K] (⋀[B]^k Ω[B⁄K]) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact (exteriorPullback K A B k).restrictScalars K

private theorem pull_generator (f : A →ₐ[K] B) {k : ℕ} (a : A) (v : Fin k → A) :
    pullForm f k (a • genWedge (K := K) v) = f a • genWedge (K := K) (f ∘ v) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  change exteriorPullback K A B k (a • exteriorPower.ιMulti A k _) = _
  rw [map_smul, exteriorPullback_wedge, ← IsScalarTower.algebraMap_smul B a]
  simp only [map_D]
  rfl

private theorem pull_genWedge (f : A →ₐ[K] B) {k : ℕ} (v : Fin k → A) :
    pullForm f k (genWedge (K := K) v) = genWedge (K := K) (f ∘ v) := by
  simpa only [one_smul, map_one] using pull_generator f (1:A) v

private theorem pullForm_id (k : ℕ) : pullForm (AlgHom.id K A) k = LinearMap.id := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators
  intro a v
  change pullForm (AlgHom.id K A) k (a • genWedge (K := K) v) = _
  rw [pull_generator]
  rfl

private theorem pullForm_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) (k : ℕ) :
    pullForm (g.comp f) k = (pullForm g k).comp (pullForm f k) := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators
  intro a v
  change pullForm (g.comp f) k (a • genWedge (K := K) v) = pullForm g k (pullForm f k (a • genWedge (K := K) v))
  rw [pull_generator, pull_generator, pull_generator]
  rfl

/-- The unrestricted ring differential is natural in arbitrary K-algebras. -/
theorem pullForm_d (f : A →ₐ[K] B) (k : ℕ) :
    (pullForm f (k+1)).comp (deRhamDifferential (A := K) k) =
      (deRhamDifferential (A := K) k).comp (pullForm f k) := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators
  intro a v
  change pullForm f (k+1) (deRhamDifferential k (a • genWedge (K := K) v)) =
    deRhamDifferential k (pullForm f k (a • genWedge (K := K) v))
  rw [universal_generator, pull_genWedge, pull_generator, universal_generator]
  apply congrArg (genWedge (K := K))
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The exterior Kähler powers form a functor to K-vector spaces. -/
def formFunctor (K : Type u) [Field K] (k : ℕ) : CommAlgCat.{u} K ⥤ ModuleCat.{u} K where
  obj A := ModuleCat.of K (⋀[A]^k Ω[A⁄K])
  map f := ModuleCat.ofHom (pullForm f.hom k)
  map_id A := ModuleCat.hom_ext <| pullForm_id (K := K) (A := A) k
  map_comp f g := ModuleCat.hom_ext <| pullForm_comp f.hom g.hom k

section Presheaf
variable {X : TopCat.{u}} (V : (Opens X)ᵒᵖ ⥤ CommAlgCat.{u} K)

abbrev formPresheaf (k : ℕ) := V ⋙ formFunctor K k

/-- The de Rham differential before sheafification. -/
def presheafDifferential (k : ℕ) : formPresheaf V k ⟶ formPresheaf V (k+1) where
  app U := ModuleCat.ofHom (deRhamDifferential (A := K) (B := V.obj U) k)
  naturality _ _ i := ModuleCat.hom_ext <| (pullForm_d (V.map i).hom k).symm

theorem presheafDifferential_squared (k : ℕ) : presheafDifferential V k ≫ presheafDifferential V (k+1) = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact deRhamDifferential_comp_deRhamDifferential (A := K) (B := V.obj U) k

abbrev formSheaf (k : ℕ) := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).obj (formPresheaf V k)

/-- Exterior differentiation on the sheaf of relative Kähler forms. -/
def sheafDifferential (k : ℕ) : formSheaf V k ⟶ formSheaf V (k+1) :=
  (presheafToSheaf (Opens.grothendieckTopology X) _).map (presheafDifferential V k)

/-- The relative de Rham complex associated to a presheaf of K-algebras. -/
def fromAlgebraPresheaf := CochainComplex.of (formSheaf V) (sheafDifferential V) (by
  intro k
  rw [sheafDifferential, sheafDifferential, ← Functor.map_comp, presheafDifferential_squared, Functor.map_zero])

theorem fromAlgebraPresheaf_d (q : ℕ) :
    (fromAlgebraPresheaf V).d q (q+1) = sheafDifferential V q := by
  simp only [fromAlgebraPresheaf, CochainComplex.of_d]

end Presheaf

/-- The relative sheaf de Rham complex in all degrees on a scheme over K. -/
abbrev sheafDeRhamComplex {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) :=
  fromAlgebraPresheaf (X := TopCat.of X) (SchemeForms.regularAlgebras p)

end
end BinomialPowerSums.UniversalExterior
