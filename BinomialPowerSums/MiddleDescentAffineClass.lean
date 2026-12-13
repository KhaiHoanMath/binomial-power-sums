import BinomialPowerSums.MiddleDescentEtale
import BinomialPowerSums.MiddleDescentClasses

/-! # The class of a dx on an affine étale chart

Vanishing in degree-one sheaf hypercohomology forces the coefficient
to be a fibre derivative in the original coordinate ring.
-/
namespace BinomialPowerSums.MiddleDescent.Etale
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra VectorSheafScalars PeriodSubquotient Opposite
open TopologicalSpace AffineRegular KaehlerDifferential EtaleCurveDeRham
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable (A : Type) [CommRing A] [Algebra K A] [Algebra (Polynomial K) A]
    [IsScalarTower K (Polynomial K) A] [Algebra.FormallyEtale (Polynomial K) A]
attribute [local instance] algRat tower

abbrev V := affineAlgebras K A
abbrev C := fromAlgebraPresheaf (V A)
abbrev G := globalComplex (C A)
abbrev J := Opens.grothendieckTopology (T A)
abbrev η (q : ℕ) := (toSheafify (J A) (formPresheaf (V A) q)).app (op ⊤)

omit [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Algebra.FormallyEtale (Polynomial K) A] in
theorem eta_bijective (q : ℕ) : Function.Bijective (η A q) := by
  have h : IsIso ((toSheafify (J A) (formPresheaf (V A) q)).app
      (op (PrimeSpectrum.basicOpen (1 : A)))) := isIso_toSheafify_exterior_basic («K» := K) (1 : A) q
  rw [PrimeSpectrum.basicOpen_one] at h
  exact (ConcreteCategory.isIso_iff_bijective _).mp h

omit [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Algebra.FormallyEtale (Polynomial K) A] in
theorem d_eta (q : ℕ) (a : ⋀[S A]^q Ω[S A⁄K]) :
    (G A).d q (q+1) (η A q a) = η A (q+1) (deRhamDifferential (A := K) q a) := by
  change ((C A).d q (q+1)).hom.app (op ⊤) _ = _
  rw [fromAlgebraPresheaf_d]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun m => m.app (op ⊤)) (toSheafify_naturality (J A)
      (presheafDifferential (V A) q)).symm)) a

def oneSection : A →ₗ[K] (G A).X 1 where
  toFun a := η A 1 (raw A a)
  map_add' a b := by simp only [raw,map_add,add_smul]
  map_smul' c a := by
    change η A 1 (raw A (c • a)) = c • η A 1 (raw A a)
    rw [← map_smul]
    apply congrArg (η A 1)
    change raw A (c • a) = c • raw A a
    rw [raw,raw,map_smul,smul_assoc]

private abbrev oneM := ModuleCat.ofHom (X := ModuleCat.of K A) (Y := (G A).X 1) (oneSection A)

private theorem oneM_closed : oneM A ≫ (G A).d 1 2 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (G A).d 1 2 (η A 1 (raw A a)) = 0
  exact (d_eta A 1 (raw A a)).trans ((congrArg (η A 2) (raw_closed A a)).trans (map_zero _))

def cycle : A →ₗ[K] (G A).cycles 1 :=
  ((G A).liftCycles (oneM A) 2 ((ComplexShape.up ℕ).next_eq' (by decide)) (oneM_closed A)).hom

theorem cycle_i (a : A) : (G A).iCycles 1 (cycle A a) = η A 1 (raw A a) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((G A).liftCycles_i (oneM A) 2 ((ComplexShape.up ℕ).next_eq' (by decide)) (oneM_closed A))) a

def affineClass : A →ₗ[K] DivisorialLog.hypercohomology (C A) 1 :=
  (cycleClassMap (C A) 1).hom.comp (cycle A)

omit [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Algebra.FormallyEtale (Polynomial K) A] in
theorem eta_zero_surjective (y : (G A).X 0) :
    ∃ b : A, η A 0 (α A b • exactWedge K (0 : Fin 0 → S A)) = y := by
  obtain ⟨z,rfl⟩ := (eta_bijective A 0).2 y
  let e := exteriorPower.zeroEquiv (S A) Ω[S A⁄K]
  have h : Function.Bijective (α A) := StructureSheaf.algebraMap_obj_top_bijective
  obtain ⟨b,hb⟩ := h.2 (e z)
  refine ⟨b,congrArg (η A 0) (e.injective ?_)⟩
  rw [map_smul,exactWedge,exteriorPower.zeroEquiv_ιMulti,smul_eq_mul,mul_one,hb]

theorem exact_of_zero (a : A) (h : affineClass A a = 0) :
    ∃ b : A, fiber K A b = a := by
  obtain ⟨y,hy⟩ := Classes.exact_of_class_zero (C A) (cycle A a) h
  obtain ⟨b,rfl⟩ := eta_zero_surjective A y
  erw [cycle_i, d_eta A 0] at hy
  have h₁ := (eta_bijective A 1).1 hy
  change deRhamDifferential (A := K) 0 (α A b • exactWedge K (0 : Fin 0 → S A)) =
    raw A a at h₁
  rw [d_exactWedge,raw] at h₁
  have h₂ := congrArg (exteriorPower.oneEquiv (S A) Ω[S A⁄K]) h₁
  rw [map_smul,exactWedge,exactWedge,exteriorPower.oneEquiv_ιMulti,
    exteriorPower.oneEquiv_ιMulti,Fin.cons_zero] at h₂
  let d := sectionDerivationOver (fiber K A) (⊤ : Opens (T A))
  have h₃ := congrArg d.liftKaehlerDifferential h₂
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at h₃
  have hd (c : A) : d (α A c) = α A (fiber K A c) := sectionDerivationOver_algebraMap _ _ _
  rw [hd,ξ,hd,fiber_x,map_one,smul_eq_mul,mul_one] at h₃
  have hi : Function.Bijective (α A) := StructureSheaf.algebraMap_obj_top_bijective
  exact ⟨b,hi.1 h₃⟩

end
end BinomialPowerSums.MiddleDescent.Etale
