import BinomialPowerSums.KatzOdaSheafInsertion
import BinomialPowerSums.KatzOdaScalarLeibniz

/-! # The parameter product rule for the absolute de Rham differential on sheaves
A rational function multiplies the geometric relative complex. It also
multiplies each sheaf of absolute forms. The failure of these latter
maps to form a cochain map is computed exactly by the parameter derivative. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite TopologicalSpace ParameterCotangent RelativePeriodAlgebra KaehlerDifferential
open scoped ExteriorAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "K" => RatFunc ℚ
private abbrev scal := ModuleCat.restrictScalars (algebraMap ℚ K)

/-- Pullback of a form is semilinear in regular functions. -/
theorem pullForm_smul {F A B : Type} [Field F] [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (f : A →ₐ[F] B) (q : ℕ) (a : A) (w : ⋀[A]^q Ω[A⁄F]) :
    pullForm f q (a • w) = f a • pullForm f q w := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  change ProductLogResidue.SplitLaurent.exteriorPullback F A B q (a • w) = _
  rw [map_smul, ← IsScalarTower.algebraMap_smul B a]
  rfl

private def absMulNat (c : K) (q : ℕ) :
    lowerAlgebras ℚ K ⋙ formFunctor ℚ q ⟶ lowerAlgebras ℚ K ⋙ formFunctor ℚ q where
  app A := ModuleCat.ofHom (((algebraMap K A c) • LinearMap.id :
    (⋀[A]^q Ω[A⁄ℚ]) →ₗ[A] _).restrictScalars ℚ)
  naturality A B f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    let x : ⋀[A]^q Ω[A⁄ℚ] := w
    change algebraMap K B c • pullForm (f.hom.restrictScalars ℚ) q x =
      pullForm (f.hom.restrictScalars ℚ) q (algebraMap K A c • x)
    rw [pullForm_smul]
    exact congrArg (fun a : B => a • _) (f.hom.commutes c).symm

private def relMulNat (c : K) (q : ℕ) : formFunctor K q ⟶ formFunctor K q where
  app A := ModuleCat.ofHom (c • LinearMap.id : (⋀[A]^q Ω[A⁄K]) →ₗ[K] _)
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun w => (map_smul (pullForm f.hom q) c w).symm

variable {X : TopCat.{0}} (V : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K)
private abbrev S := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)
private abbrev absV := V ⋙ lowerAlgebras ℚ K
private abbrev rP (c : K) (q : ℕ) := Functor.whiskerRight (Functor.whiskerLeft V (relMulNat c q)) scal

/-- Scalar multiplication on the sheaf of absolute q-forms. -/
def absoluteSheafScalar (c : K) (q : ℕ) :
    (fromAlgebraPresheaf (absV V)).X q ⟶ (fromAlgebraPresheaf (absV V)).X q :=
  S.map (Functor.whiskerLeft V (absMulNat c q))

/-- Multiplication by c on the entire relative complex of rational vector sheaves. -/
def relativeSheafScalar (c : K) :
    relativeOverBase (k := ℚ) V ⟶ relativeOverBase (k := ℚ) V := by
  refine CochainComplex.ofHom (X := relativeOverBase (k := ℚ) V) (Y := relativeOverBase (k := ℚ) V)
    (fun q => S.map (rP V c q)) ?_
  intro q
  simp only [relativeOverBase, CochainComplex.of_d]
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg S.map
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let x : ⋀[V.obj U]^q Ω[V.obj U⁄K] := w
  exact map_smul (deRhamDifferential (A := K) (B := V.obj U) q) c x

/-- The scalar commutator is insertion of dz, times dc/dz, after projection. -/
theorem absoluteSheafScalar_d (c : K) (q : ℕ) :
    absoluteSheafScalar V c q ≫ (fromAlgebraPresheaf (absV V)).d q (q+1) =
      (fromAlgebraPresheaf (absV V)).d q (q+1) ≫ absoluteSheafScalar V c (q+1) +
      (baseProjectionSheafComplex (k := ℚ) V).f q ≫
        (relativeSheafScalar V (rationalParameter.deriv c)).f q ≫ insertDzSheaf V q := by
  rw [fromAlgebraPresheaf_d]
  change S.map _ ≫ S.map _ = S.map _ ≫ S.map _ + S.map _ ≫ S.map _ ≫ S.map _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add]
  apply congrArg S.map
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let x : ⋀[V.obj U]^q Ω[V.obj U⁄ℚ] := w
  change deRhamDifferential (A := ℚ) q (algebraMap K (V.obj U) c • x) =
    algebraMap K (V.obj U) c • deRhamDifferential (A := ℚ) q x +
    canonicalWedgeDz q ((rationalParameter.deriv c) • baseProjection ℚ K (V.obj U) q x)
  rw [absolute_d_scalar, ← IsScalarTower.algebraMap_smul (V.obj U) (rationalParameter.deriv c),
    (canonicalWedgeDz (A := V.obj U) q).map_smul]

/-- Insertion of dz is linear with respect to the parameter field. -/
theorem relativeSheafScalar_insertDz (c : K) (q : ℕ) :
    (relativeSheafScalar V c).f q ≫ insertDzSheaf V q =
      insertDzSheaf V q ≫ absoluteSheafScalar V c (q+1) := by
  change S.map _ ≫ S.map _ = S.map _ ≫ S.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg S.map
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let x : ⋀[V.obj U]^q Ω[V.obj U⁄K] := w
  change canonicalWedgeDz q (c • x) = algebraMap K (V.obj U) c • canonicalWedgeDz q x
  rw [← IsScalarTower.algebraMap_smul (V.obj U) c, map_smul]

/-- The projection of absolute forms respects multiplication by c. -/
theorem absoluteSheafScalar_project (c : K) (q : ℕ) :
    absoluteSheafScalar V c q ≫ (baseProjectionSheafComplex (k := ℚ) V).f q =
      (baseProjectionSheafComplex (k := ℚ) V).f q ≫ (relativeSheafScalar V c).f q := by
  change S.map _ ≫ S.map _ = S.map _ ≫ S.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg S.map
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let x : ⋀[V.obj U]^q Ω[V.obj U⁄ℚ] := w
  change baseProjection ℚ K (V.obj U) q (algebraMap K (V.obj U) c • x) =
    c • baseProjection ℚ K (V.obj U) q x
  rw [map_smul, IsScalarTower.algebraMap_smul]


end
end BinomialPowerSums.UniversalExterior
