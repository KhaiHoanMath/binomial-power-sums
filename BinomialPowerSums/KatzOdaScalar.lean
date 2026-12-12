import BinomialPowerSums.KatzOdaSheaves

/-! # The scalar defect on the absolute de Rham complex

Multiplication by a rational function a(z) commutes with the projection
and with wedging by dz. The commutator with the absolute differential is
the composite of the projection, multiplication by a'(z) and the canonical
insertion of dz. We check it on generators without choosing a lift of the
parameter derivation.
-/
namespace BinomialPowerSums.ParameterCotangent
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativePeriodAlgebra
open scoped ExteriorAlgebra
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Algebra
variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]

omit [Algebra K A] [IsScalarTower ℚ K A] in
private theorem exact_cons (q : ℕ) (b : A) (x : Fin q → A) :
    exactWedge ℚ (Fin.cons b x) =
      exteriorPower.ιMulti A (q+1) (Matrix.vecCons (D ℚ A b) (D ℚ A ∘ x)) := by
  exact congrArg (exteriorPower.ιMulti A (q+1)) (Fin.comp_cons _ _ _)

/-- The action of a coefficient on a fixed exterior power as an endomorphism. -/
def scalarForm (k : Type) [Field k] [Algebra k A] (a : A) (q : ℕ) :
    (⋀[A]^q Ω[A⁄k]) →ₗ[k] (⋀[A]^q Ω[A⁄k]) :=
  (a • LinearMap.id : (⋀[A]^q Ω[A⁄k]) →ₗ[A] (⋀[A]^q Ω[A⁄k])).restrictScalars k

theorem absoluteScalarDefect (a : K) (q : ℕ) :
    (deRhamDifferential (A:=ℚ) (B:=A) q).comp (scalarForm ℚ (algebraMap K A a) q) =
      (scalarForm ℚ (algebraMap K A a) (q+1)).comp (deRhamDifferential (A:=ℚ) q) +
      (((canonicalWedgeDz (A:=A) q).comp
        ((algebraMap K A (rationalParameter.deriv a) : A) • projection (S:=A) q)).restrictScalars ℚ) := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators
  intro b x
  change deRhamDifferential (A:=ℚ) q ((algebraMap K A a) • b • exactWedge ℚ x) =
    (algebraMap K A a) • deRhamDifferential (A:=ℚ) q (b • exactWedge ℚ x) +
      canonicalWedgeDz q ((algebraMap K A (rationalParameter.deriv a)) •
        projection (S:=A) q (b • exactWedge ℚ x))

  have h : projection (S:=A) q (exactWedge ℚ x) = exactWedge K x := by
    simp only [projection, exactWedge, exteriorPower.map_apply_ιMulti, Function.comp_def,
      map_D, Algebra.algebraMap_self_apply]
  rw [smul_smul, d_exactWedge, d_exactWedge, map_smul (projection (S:=A) q), h,
    map_smul, map_smul, canonicalWedgeDz_exactWedge, exact_cons, exact_cons, exact_cons]
  rw [Derivation.leibniz, absoluteD_scalar, AlternatingMap.map_vecCons_add,
    AlternatingMap.map_vecCons_smul, AlternatingMap.map_vecCons_smul,
    AlternatingMap.map_vecCons_smul, smul_comm b]
  rfl
end Algebra

private instance (priority := 50) lowerAlg (A : CommAlgCat.{0} K) : Algebra ℚ A :=
  ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra

private instance (priority := 50) lowerTower (A : CommAlgCat.{0} K) : IsScalarTower ℚ K A := by
  constructor
  intro q r x
  rw [RatFunc.smul_eq_C_mul]
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  have h : (algebraMap K A).comp RatFunc.C = algebraMap ℚ A := Subsingleton.elim _ _
  rw [show algebraMap K A (RatFunc.C q) = algebraMap ℚ A q from RingHom.congr_fun h q]

private theorem pull_scalar {A B : CommAlgCat.{0} K} (f : A ⟶ B) (a : K) (q : ℕ) (x : ⋀[A]^q Ω[A⁄ℚ]) :
    pullForm (f.hom.restrictScalars ℚ) q (algebraMap K A a • x) =
      algebraMap K B a • pullForm (f.hom.restrictScalars ℚ) q x := by
  let g := f.hom.restrictScalars ℚ
  let := g.toRingHom.toAlgebra
  have : IsScalarTower ℚ A B := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  change exteriorPullback ℚ A B q (algebraMap K A a • x) = algebraMap K B a • exteriorPullback ℚ A B q x
  rw [map_smul, ← IsScalarTower.algebraMap_smul B (algebraMap K A a)]
  exact congrArg (· • exteriorPullback ℚ A B q x) (f.hom.commutes a)

variable {T : TopCat.{0}} (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K)
private abbrev absV := V ⋙ lowerAlgebras ℚ K
private abbrev res := ModuleCat.restrictScalars (algebraMap ℚ K)
private abbrev relP (q : ℕ) := formPresheaf V q ⋙ res
private abbrev relD (q : ℕ) := Functor.whiskerRight (presheafDifferential V q) res
private abbrev Sh := presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat.{0} ℚ)
private abbrev rel := relativeOverBase (k:=ℚ) V
private abbrev abs := fromAlgebraPresheaf (absV V)

def scalarAbsoluteP (a : K) (q : ℕ) : formPresheaf (absV V) q ⟶ formPresheaf (absV V) q where
  app U := ModuleCat.ofHom (scalarForm ℚ (algebraMap K (V.obj U) a) q)
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x => (pull_scalar (V.map f) a q x).symm

def scalarFormsP (a : K) (q : ℕ) : formPresheaf V q ⟶ formPresheaf V q where
  app U := ModuleCat.ofHom (a • (LinearMap.id : (formPresheaf V q).obj U →ₗ[K] _))
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (map_smul ((formPresheaf V q).map f).hom a x).symm)

def scalarRelativeP (a : K) (q : ℕ) : relP V q ⟶ relP V q :=
  Functor.whiskerRight (scalarFormsP V a q) res

private abbrev dzP (q : ℕ) : relP V q ⟶ formPresheaf (absV V) (q+1) :=
  Functor.whiskerLeft V (wedgeDzNat q)

private abbrev projP (q : ℕ) : formPresheaf (absV V) q ⟶ relP V q :=
  Functor.whiskerLeft V (baseProjectionNat q)

private theorem scalarRelativeP_d (a : K) (q : ℕ) :
    scalarRelativeP V a q ≫ relD V q = relD V q ≫ scalarRelativeP V a (q+1) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : ⋀[V.obj U]^q Ω[V.obj U⁄K] := x
  exact map_smul (deRhamDifferential (A:=K) (B:=V.obj U) q) a y

private theorem scalarAbsoluteP_proj (a : K) (q : ℕ) :
    scalarAbsoluteP V a q ≫ projP V q = projP V q ≫ scalarRelativeP V a q := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : ⋀[V.obj U]^q Ω[V.obj U⁄ℚ] := x
  change projection (S:=V.obj U) q (algebraMap K (V.obj U) a • y) =
    a • projection (S:=V.obj U) q y
  rw [map_smul, IsScalarTower.algebraMap_smul]

private theorem scalarAbsoluteP_dz (a : K) (q : ℕ) :
    dzP V q ≫ scalarAbsoluteP V a (q+1) = scalarRelativeP V a q ≫ dzP V q := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : ⋀[V.obj U]^q Ω[V.obj U⁄K] := x
  change algebraMap K (V.obj U) a • canonicalWedgeDz (A:=V.obj U) q y =
    canonicalWedgeDz q (a • y)
  rw [← IsScalarTower.algebraMap_smul (V.obj U) a, map_smul]

private theorem scalarAbsoluteP_d (a : K) (q : ℕ) :
    scalarAbsoluteP V a q ≫ presheafDifferential (absV V) q =
      presheafDifferential (absV V) q ≫ scalarAbsoluteP V a (q+1) +
      projP V q ≫ scalarRelativeP V (rationalParameter.deriv a) q ≫ dzP V q := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (absoluteScalarDefect (A:=V.obj U) a q) x
  simp only [LinearMap.add_apply, LinearMap.restrictScalars_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, IsScalarTower.algebraMap_smul] at h
  exact h

/-- Multiplication by a scalar on the relative complex as a complex over ℚ. -/
def scalarRelative (a : K) : rel V ⟶ rel V :=
  CochainComplex.ofHom (fun n => Sh.map (scalarRelativeP V a n)) fun q => by
    rw [show (rel V).d q (q+1) = Sh.map (relD V q) by apply CochainComplex.of_d,
      ← Functor.map_comp, ← Functor.map_comp, scalarRelativeP_d]

/-- Scalar multiplication on absolute forms only acts degree by degree. -/
def scalarAbsolute (a : K) (q : ℕ) : (abs V).X q ⟶ (abs V).X q :=
  Sh.map (scalarAbsoluteP V a q)

theorem scalarAbsolute_proj (a : K) (q : ℕ) :
    scalarAbsolute V a q ≫ (katzOdaSequence V).g.f q =
      (katzOdaSequence V).g.f q ≫ (scalarRelative V a).f q := by
  change Sh.map (scalarAbsoluteP V a q) ≫ Sh.map (projP V q) =
    Sh.map (projP V q) ≫ Sh.map (scalarRelativeP V a q)
  rw [← Functor.map_comp, ← Functor.map_comp, scalarAbsoluteP_proj]

theorem scalarAbsolute_dz (a : K) (q : ℕ) :
    (dzInclusion V).f (q+1) ≫ scalarAbsolute V a (q+1) =
      (scalarRelative V a).f q ≫ (dzInclusion V).f (q+1) := by
  change Sh.map (dzP V q) ≫ Sh.map (scalarAbsoluteP V a (q+1)) =
    Sh.map (scalarRelativeP V a q) ≫ Sh.map (dzP V q)
  rw [← Functor.map_comp, ← Functor.map_comp, scalarAbsoluteP_dz]

theorem scalarAbsolute_d (a : K) (q : ℕ) :
    scalarAbsolute V a q ≫ (abs V).d q (q+1) =
      (abs V).d q (q+1) ≫ scalarAbsolute V a (q+1) +
      (show (abs V).X q ⟶ (abs V).X (q+1) from
      (katzOdaSequence V).g.f q ≫ (scalarRelative V (rationalParameter.deriv a)).f q ≫
        (dzInclusion V).f (q+1)) := by
  rw [fromAlgebraPresheaf_d]
  change Sh.map (scalarAbsoluteP V a q) ≫ Sh.map (presheafDifferential (absV V) q) =
    Sh.map (presheafDifferential (absV V) q) ≫ Sh.map (scalarAbsoluteP V a (q+1)) +
      Sh.map (projP V q) ≫ Sh.map (scalarRelativeP V (rationalParameter.deriv a) q) ≫ Sh.map (dzP V q)
  rw [← Functor.map_comp, scalarAbsoluteP_d, Functor.map_add]
  simp only [Functor.map_comp]

end
end BinomialPowerSums.ParameterCotangent
