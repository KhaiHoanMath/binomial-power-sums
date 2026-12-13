import BinomialPowerSums.CanonicalDzDifferential
import BinomialPowerSums.UniversalExteriorComparison

/-! # Graded splitting induced by a parameter derivation

A lift of the parameter derivation determines a splitting of the projection
of absolute forms to relative forms, natural in maps commuting with the
derivation. In a commuting frame it coincides with the spatial lift. Its
defect in commuting with the de Rham differential is wedging with dz after
the coefficientwise parameter action. -/

namespace BinomialPowerSums.ParameterCotangent
open KaehlerDifferential UniversalExterior ProductLogResidue.SplitLaurent RelativePeriodAlgebra
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]
  [CommRing B] [Algebra ℚ B] [Algebra K B] [IsScalarTower ℚ K B]
  (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A (rationalParameter.deriv r))

theorem liftOne_D (a : A) : liftOne P hP (D K A a) = D ℚ A a - P a • dz A := by
  apply (split A P hP).injective
  change split A P hP ((split A P hP).symm (D K A a, 0)) = _
  rw [LinearEquiv.apply_symm_apply, map_sub, split_D, map_smul,
    show split A P hP (dz A) = (0,1) from coordinates_dz A P hP]
  apply Prod.ext <;> simp

/-- The splitting on all exterior powers, independent of any choice of frame. -/
def spatialSection (q : ℕ) : (⋀[A]^q Ω[A⁄K]) →ₗ[A] (⋀[A]^q Ω[A⁄ℚ]) :=
  exteriorPower.map q (liftOne P hP)

@[simp] theorem projection_spatialSection {q : ℕ} (x : ⋀[A]^q Ω[A⁄K]) :
    projection q (spatialSection P hP q x) = x := by
  have h : (projection (S := A) q).comp (spatialSection P hP q) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change projection q (spatialSection P hP q (exteriorPower.ιMulti A q v)) =
      exteriorPower.ιMulti A q v
    simp only [projection, spatialSection, exteriorPower.map_apply_ιMulti, Function.comp_def,
      projection_liftOne]
  exact LinearMap.congr_fun h x

variable (Q : Derivation ℤ B B)
  (hQ : ∀ r : K, Q (algebraMap K B r) = algebraMap K B (rationalParameter.deriv r))

theorem spatialSection_natural (f : A →ₐ[K] B) (hf : ∀ x, f (P x) = Q (f x)) (q : ℕ) :
    (pullForm (f.restrictScalars ℚ) q).comp ((spatialSection P hP q).restrictScalars ℚ) =
      ((spatialSection Q hQ q).restrictScalars ℚ).comp ((pullForm f q).restrictScalars ℚ) := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators («K» := K)
  intro a v
  change pullForm (f.restrictScalars ℚ) q (spatialSection P hP q (a • exactWedge K v)) =
    spatialSection Q hQ q (pullForm f q (a • exactWedge K v))
  rw [pull_exactWedge, map_smul (spatialSection P hP q), map_smul (spatialSection Q hQ q)]
  let g := f.restrictScalars ℚ
  let := g.toRingHom.toAlgebra
  have : IsScalarTower ℚ A B := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  change exteriorPullback ℚ A B q (a • spatialSection P hP q (exactWedge K v)) = _
  rw [map_smul, ← IsScalarTower.algebraMap_smul B a, spatialSection, spatialSection,
    exactWedge, exactWedge, exteriorPower.map_apply_ιMulti, exteriorPullback_wedge,
    exteriorPower.map_apply_ιMulti]
  apply congrArg (f a • ·)
  apply congrArg (exteriorPower.ιMulti B q)
  funext i
  simp only [Function.comp_apply, liftOne_D, map_sub, map_D, map_smul, dz]
  rw [← IsScalarTower.algebraMap_smul B (P _)]
  change D ℚ B (f (v i)) - f (P (v i)) • D ℚ B (f (algebraMap K A RatFunc.X)) = _
  rw [hf, f.commutes]

variable {d : ℕ} (b : Module.Basis (Fin d) A Ω[A⁄K])

private theorem liftOne_normal (v : Ω[A⁄K]) : (absoluteFrame P hP b).coord 0 (liftOne P hP v) = 0 := by
  change (absoluteFrame P hP b).repr ((split A P hP).symm (v,0)) 0 = 0
  simp only [absoluteFrame, Module.Basis.repr_reindex_apply, Equiv.symm_symm, finSuccEquiv_zero,
    Equiv.optionEquivSumPUnit_none, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    Module.Basis.prod_repr_inr, Module.Basis.singleton_repr]

private theorem spatialSection_normal {q : ℕ} (x : ⋀[A]^(q+1) Ω[A⁄K]) (s : Fin q ↪o Fin d) :
    formCoordinates (absoluteFrame P hP b) (q+1) (spatialSection P hP (q+1) x) (normalTuple s) = 0 := by
  let f := (LinearMap.proj (normalTuple s)).comp
    ((formCoordinates (absoluteFrame P hP b) (q+1)).toLinearMap.comp (spatialSection P hP (q+1)))
  have h : f = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change formCoordinates (absoluteFrame P hP b) (q+1)
      (spatialSection P hP (q+1) (exteriorPower.ιMulti A (q+1) v)) (normalTuple s) = 0
    rw [spatialSection, exteriorPower.map_apply_ιMulti, formCoordinates_wedge]
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    exact liftOne_normal P hP b (v i)
  exact LinearMap.congr_fun h x

theorem spatialSection_eq_liftForm {q : ℕ} (x : ⋀[A]^q Ω[A⁄K]) :
    spatialSection P hP q x = liftForm P hP b x := by
  apply (formCoordinates (absoluteFrame P hP b) q).injective
  funext s
  rw [liftForm, LinearEquiv.apply_symm_apply]
  have ht (t : Fin q ↪o Fin d) :
      formCoordinates (absoluteFrame P hP b) q (spatialSection P hP q x) (tangentTuple t) =
        spatialLift (formCoordinates b q x) (tangentTuple t) := by
    rw [← tangent_projection, spatialLift_tangent]
    exact congrArg (fun u => formCoordinates b q u t) (projection_spatialSection P hP x)
  cases q with
  | zero =>
    let t : Fin 0 ↪o Fin d := OrderEmbedding.ofStrictMono Fin.elim0 (fun {i} => Fin.elim0 i)
    rw [show s = tangentTuple t from DFunLike.ext _ _ fun i => Fin.elim0 i]
    exact ht t
  | succ q =>
    obtain ⟨s,rfl⟩ | ⟨s,rfl⟩ := tuple_cases s
    · exact ht s
    · rw [spatialSection_normal, spatialLift_normal]

/-- In a frame commuting with the parameter field, the entire defect of
the graded splitting is the parameter action followed by dz insertion. -/
theorem spatialSection_defect
    (hp : ∀ i, Function.Commute P (frameDerivative b i))
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    {q : ℕ} (x : ⋀[A]^q Ω[A⁄K]) :
    deRhamDifferential (A := ℚ) q (spatialSection P hP q x) =
      spatialSection P hP (q+1) (deRhamDifferential (A := K) q x) +
        canonicalWedgeDz q (parameterAction P b x) := by
  rw [← frameExteriorD_eq_universal b hb,
    ← frameExteriorD_eq_universal _ (absoluteFrame_commute P hP b hp hb),
    spatialSection_eq_liftForm P hP b, spatialSection_eq_liftForm P hP b,
    canonicalWedgeDz_eq_lift P hP]
  let y := frameExteriorD (absoluteFrame P hP b) q (liftForm P hP b x) -
    liftForm P hP b (frameExteriorD b q x)
  have hy : projection (q+1) y = 0 := by
    rw [show y = _ - _ from rfl, map_sub, projection_d, projection,
      projection_liftForm, projection, projection_liftForm, sub_self]
  have hc : parameterCoefficient P hP b y = parameterAction P b x := by
    rw [← katzOda_liftForm P hP b x]
    simp only [parameterCoefficient, y, map_sub, Pi.sub_apply, liftForm,
      LinearEquiv.apply_symm_apply, spatialLift_normal, sub_zero]
  apply sub_eq_iff_eq_add'.mp
  exact (wedgeDz_parameterCoefficient P hP b y hy).symm.trans
    (congrArg (wedgeDz P hP q) hc)

end
end BinomialPowerSums.ParameterCotangent
