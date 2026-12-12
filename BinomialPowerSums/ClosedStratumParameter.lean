import BinomialPowerSums.KatzOdaSectionModels
import BinomialPowerSums.ClosedStratumGeneration

/-! # The Katz–Oda maps on closed strata

Projection and dz insertion on the direct image are computed by the
ordinary parameter operations on ambient forms. Here absolute forms use
the composite structure morphism on each closed subscheme. -/

namespace BinomialPowerSums.ClosedForms
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open ParameterCotangent
open scoped ExteriorAlgebra
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (I : X.IdealSheafData)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

local notation "p₀" => absoluteStructure p ℚ
local notation "W" => SchemeForms.regularAlgebras (I.subschemeι ≫ p₀)
local notation "F" => SchemeForms.regularAlgebras (I.subschemeι ≫ p)

private def rationalEquiv {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A ≃+* B) : A ≃ₐ[ℚ] B :=
  { f with
    commutes' := fun a => RingHom.congr_fun
      (show f.toRingHom.comp (algebraMap ℚ A) = algebraMap ℚ B from Subsingleton.elim _ _) a }

/-- The absolute structure algebras on the closed subscheme are its
ordinary structure algebras with scalars restricted. -/
def stratumBaseIso : W ≅ F ⋙ lowerAlgebras ℚ K :=
  NatIso.ofComponents (fun V => CommAlgCat.isoMk
    (show (W).obj V ≃ₐ[ℚ] (F ⋙ lowerAlgebras ℚ K).obj V from
      rationalEquiv (A:=(W).obj V) (B:=(F ⋙ lowerAlgebras ℚ K).obj V)
        (RingEquiv.refl (I.subscheme.presheaf.obj V)))) (by intros; rfl)

variable (V : X.Opens) (q : ℕ)


abbrev relativeSections :=
  (ModuleCat.restrictScalars.{0} (algebraMap ℚ K)).obj (sections p I V q)

/-- The right arrow of the original sheaf sequence in closed-stratum sections. -/
def sectionProject : sections p₀ I V q ⟶ relativeSections p I V q :=
  (modelProject (stratumBaseIso p I) q).hom.app (op (I.subschemeι ⁻¹ᵁ V))

/-- The left arrow of the original sheaf sequence in closed-stratum sections. -/
def sectionInsert : relativeSections p I V q ⟶ sections p₀ I V (q+1) :=
  (modelInsert (stratumBaseIso p I) q).hom.app (op (I.subschemeι ⁻¹ᵁ V))

private theorem towerRat (A : Type) [CommRing A] [Algebra ℚ A] [Algebra K A] :
    IsScalarTower ℚ K A := by
  constructor
  intro q r a
  rw [RatFunc.smul_eq_C_mul]
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  have h : (algebraMap K A).comp RatFunc.C = algebraMap ℚ A := Subsingleton.elim _ _
  rw [show algebraMap K A (RatFunc.C q) = algebraMap ℚ A q from RingHom.congr_fun h q]

private instance (priority := 1200) lowerAmbient : Algebra ℚ (ambient p V) :=
  inferInstanceAs (Algebra ℚ (ambient p₀ V))
private instance towerAmbient : IsScalarTower ℚ K (ambient p V) :=
  towerRat _
private instance (priority := 1200) lowerStratum : Algebra ℚ (stratum p I V) :=
  ((algebraMap K (stratum p I V)).comp (algebraMap ℚ K)).toAlgebra
private instance towerStratum : IsScalarTower ℚ K (stratum p I V) :=
  towerRat _

private theorem pull_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C]
    (f : A →ₐ[ℚ] B) (g : B →ₐ[ℚ] C) (q : ℕ) (x : ⋀[A]^q Ω[A⁄ℚ]) :
    pullForm g q (pullForm f q x) = pullForm (g.comp f) q x :=
  ConcreteCategory.congr_hom ((formFunctor ℚ q).map_comp (CommAlgCat.ofHom f)
    (CommAlgCat.ofHom g)).symm x

private theorem rebase_pull (x : ⋀[ambient p V]^q Ω[ambient p V⁄ℚ]) :
    pullForm ((stratumBaseIso p I).hom.app (op (I.subschemeι ⁻¹ᵁ V))).hom q (pullForm (toStratum p₀ I V) q x) =
      pullForm ((toStratum p I V).restrictScalars ℚ) q x := by
  rw [pull_comp]
  rfl

private theorem rebase_pull_inv (x : ⋀[ambient p V]^q Ω[ambient p V⁄ℚ]) :
    pullForm ((stratumBaseIso p I).inv.app (op (I.subschemeι ⁻¹ᵁ V))).hom q
        (pullForm ((toStratum p I V).restrictScalars ℚ) q x) =
      pullForm (toStratum p₀ I V) q x := by
  rw [pull_comp]
  rfl

/-- Projection on a closed stratum agrees with projection on ambient coefficients. -/
theorem sectionProject_fromAmbient (x : ⋀[ambient p V]^q Ω[ambient p V⁄ℚ]) :
    sectionProject p I V q (fromAmbient p₀ I V q x) =
      fromAmbient p I V q (projection (S:=ambient p V) q x) := by
  have h := NatTrans.congr_app (modelProject_unit (stratumBaseIso p I) q) (op (I.subschemeι ⁻¹ᵁ V))
  refine (ConcreteCategory.congr_hom h (pullForm (toStratum p₀ I V) q x)).trans ?_
  change unit p I V q (projection (S:=stratum p I V) q
    (pullForm ((stratumBaseIso p I).hom.app (op (I.subschemeι ⁻¹ᵁ V))).hom q (pullForm (toStratum p₀ I V) q x))) = _
  rw [rebase_pull]
  exact congrArg (unit p I V q)
    (LinearMap.congr_fun (baseProjection_natural (k:=ℚ) (toStratum p I V) q) x)

/-- Insertion on a closed stratum is induced by insertion in the ambient forms. -/
theorem sectionInsert_fromAmbient (x : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    sectionInsert p I V q (fromAmbient p I V q x) =
      fromAmbient p₀ I V (q+1) (canonicalWedgeDz (A:=ambient p V) q x) := by
  have h := NatTrans.congr_app (modelInsert_unit (stratumBaseIso p I) q) (op (I.subschemeι ⁻¹ᵁ V))
  refine (ConcreteCategory.congr_hom h (pullForm (toStratum p I V) q x)).trans ?_
  change unit p₀ I V (q+1) (pullForm ((stratumBaseIso p I).inv.app (op (I.subschemeι ⁻¹ᵁ V))).hom (q+1)
    (canonicalWedgeDz (A:=stratum p I V) q (pullForm (toStratum p I V) q x))) = _
  have hw : canonicalWedgeDz (A:=stratum p I V) q (pullForm (toStratum p I V) q x) =
      pullForm ((toStratum p I V).restrictScalars ℚ) (q+1)
        (canonicalWedgeDz (A:=ambient p V) q x) :=
    (LinearMap.congr_fun (canonicalWedgeDz_natural (toStratum p I V) q) x).symm
  rw [hw,rebase_pull_inv]
  rfl

end
end BinomialPowerSums.ClosedForms
