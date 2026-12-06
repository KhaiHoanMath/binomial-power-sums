import BinomialPowerSums.DeRhamChangeOfBaseField

/-! # Absolute to relative de Rham on a scheme over a field tower

On a scheme over K, every regular function supplies a differential over k
and one over K. Passing to the latter commutes with restriction of sections
and with exterior differentiation. Sheafification gives the canonical
projection, viewed as a cochain map over k. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open scoped ExteriorAlgebra ZeroObject
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option backward.isDefEq.respectTransparency false

private instance (priority := 50) lowerAlg (A : CommAlgCat.{u} K) : Algebra k A :=
  ((algebraMap K A).comp (algebraMap k K)).toAlgebra

private instance (priority := 50) lowerTower (A : CommAlgCat.{u} K) : IsScalarTower k K A :=
  IsScalarTower.of_algebraMap_eq (R := k) (S := K) (A := A) fun _ => rfl

/-- View a K-algebra as an algebra over k via k → K. -/
def lowerAlgebras (k K : Type u) [Field k] [Field K] [Algebra k K] :
    CommAlgCat.{u} K ⥤ CommAlgCat.{u} k where
  obj A := CommAlgCat.of k A
  map f := CommAlgCat.ofHom (f.hom.restrictScalars k)
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev scalars := ModuleCat.restrictScalars (algebraMap k K)

/-- Changing the field of constants is natural on all algebra-valued points. -/
def baseProjectionNat (q : ℕ) :
    lowerAlgebras k K ⋙ formFunctor k q ⟶ formFunctor K q ⋙ scalars (k := k) where
  app A := ModuleCat.ofHom (X := ((lowerAlgebras k K ⋙ formFunctor k q).obj A))
    (Y := ((formFunctor K q ⋙ scalars (k := k)).obj A))
    { toFun := baseProjection k K A q
      map_add' := map_add _
      map_smul' := fun c x => by
        let w : ⋀[A]^q Ω[A⁄k] := x
        change baseProjection k K A q ((algebraMap k A c) • w) =
          (algebraMap k K c) • (baseProjection k K A q w)
        rw [map_smul, ← IsScalarTower.algebraMap_smul A (algebraMap k K c)]
        rfl }
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun w =>
    LinearMap.congr_fun (baseProjection_natural (k := k) f.hom q) w

variable {X : TopCat.{u}} (V : (Opens X)ᵒᵖ ⥤ CommAlgCat.{u} K)
private abbrev absV := V ⋙ lowerAlgebras k K
private abbrev relP (q : ℕ) := formPresheaf V q ⋙ scalars (k := k)
private abbrev relD (q : ℕ) := Functor.whiskerRight (presheafDifferential V q) (scalars (k := k))
private abbrev S := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)

/-- The relative de Rham complex expressed as sheaves of k-vector spaces,
with restriction of scalars taken before sheafification. -/
def relativeOverBase := CochainComplex.of (fun q => (S (k := k)).obj (relP (k := k) V q))
    (fun q => (S (k := k)).map (relD (k := k) V q)) (by
  intro q
  rw [← Functor.map_comp]
  have h : relD (k := k) V q ≫ relD (k := k) V (q+1) = 0 := by
    apply NatTrans.ext
    funext U
    change (scalars (k := k)).map _ ≫ (scalars (k := k)).map _ = 0
    rw [← Functor.map_comp]
    have hU := congrArg (fun f => f.app U) (presheafDifferential_squared V q)
    rw [show (presheafDifferential V q).app U ≫ (presheafDifferential V (q+1)).app U = 0 from hU, Functor.map_zero]
  rw [h, Functor.map_zero])

private abbrev projP (q : ℕ) : formPresheaf (absV (k := k) V) q ⟶ relP (k := k) V q :=
  Functor.whiskerLeft V (baseProjectionNat q)

private theorem projP_comm (q : ℕ) :
    projP (k := k) V q ≫ relD (k := k) V q =
      presheafDifferential (absV (k := k) V) q ≫ projP (k := k) V (q+1) := by
  apply NatTrans.ext
  funext U
  exact ModuleCat.hom_ext <| LinearMap.ext fun w =>
    LinearMap.congr_fun (baseProjection_d (k := k) (K := K) (A := V.obj U) q).symm w

/-- The canonical morphism of sheaf complexes from absolute k-forms to relative
K-forms, in every degree. -/
def baseProjectionSheafComplex :
    fromAlgebraPresheaf (absV (k := k) V) ⟶ relativeOverBase (k := k) V := by
  refine CochainComplex.ofHom (X := fromAlgebraPresheaf (absV (k := k) V))
    (Y := relativeOverBase (k := k) V) (fun q => (S (k := k)).map (projP (k := k) V q)) ?_
  intro q
  rw [fromAlgebraPresheaf_d]
  simp only [relativeOverBase, CochainComplex.of_d, sheafDifferential]
  rw [← Functor.map_comp, ← Functor.map_comp, projP_comm]

/-- The projection on sheaves is an epimorphism in every degree. -/
theorem baseProjectionSheafComplex_epi (q : ℕ) :
    Epi ((baseProjectionSheafComplex (k := k) V).f q) := by
  have h : Epi (projP (k := k) V q) := by
    rw [NatTrans.epi_iff_epi_app]
    intro U
    exact (ModuleCat.epi_iff_surjective _).2 (baseProjection_surjective (k := k) (K := K) (A := V.obj U) q)
  change Epi ((S (k := k)).map (projP (k := k) V q))
  infer_instance

/-- In degree zero the projection is the identity on regular functions,
expressed through the two degree-zero exterior powers. -/
theorem baseProjectionSheafComplex_iso_zero :
    IsIso ((baseProjectionSheafComplex (k := k) V).f 0) := by
  have h : IsIso (projP (k := k) V 0) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).2
      (baseProjection_zero_bijective (k := k) (K := K) (A := V.obj U))
  change IsIso ((S (k := k)).map (projP (k := k) V 0))
  infer_instance

/-- The absolute-to-relative projection on the scheme with structure morphism p. -/
abbrev schemeBaseProjection {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of K)) :=
  baseProjectionSheafComplex (k := k) (X := TopCat.of Y) (SchemeForms.regularAlgebras p)

end
end BinomialPowerSums.UniversalExterior
