import BinomialPowerSums.KatzOrderForms
import BinomialPowerSums.ComparisonPositiveFormula

/-! # The diagonal and edge terms of the Katz–Oda derivative

The intrinsic construction by jets agrees with the derivative obtained by
lifting a relative form to an absolute form, differentiating, contracting
with the parameter vector field and projecting to relative forms. The
change of local splitting along a restriction gives the edge term. Its
integrality follows directly from integrality of the lifts on functions.
-/

namespace BinomialPowerSums.KatzOrder
open KaehlerDifferential UniversalExterior ParameterCotangent ProductLogResidue.SplitLaurent
open RelativePeriodAlgebra PeriodSubquotient AffineComparison KaehlerLie
open LogBoundary (contraction_wedge)
open scoped ExteriorAlgebra Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]
  {B : Type} [CommRing B] [Algebra ℚ B] [Algebra K B] [IsScalarTower ℚ K B]
  (L : Lift K A) (Q : Lift K B) (f : A →ₐ[K] B) {n : ℕ}

theorem affine_lie_deriv (n : ℕ) :
    (AffineComparison.lie L.P L.onBase n).deriv = L.liePower n := by
  apply ext_on_exact_generators
  intro a v
  change (AffineComparison.lie L.P L.onBase n).deriv (a • exactWedge K v) =
    L.liePower n (a • exactWedge K v)
  rw [L.liePower_generator]
  cases n with
  | succ n => exact lie_generator L.P L.onBase a v
  | zero =>
    rw [Fintype.sum_empty,add_zero]
    have h : spatialSection L.P L.onBase 0 (exactWedge K v) = exactWedge ℚ v := by
      rw [spatialSection,exactWedge,exteriorPower.map_apply_ιMulti]
      exact congrArg (exteriorPower.ιMulti A 0) (funext fun i => Fin.elim0 i)
    change normal L.P 0 (deRhamDifferential (A := ℚ) 0
      (spatialSection L.P L.onBase 0 (a • exactWedge K v))) = _
    rw [map_smul,h,d_exactWedge,normal,LinearMap.comp_apply,exactWedge,contraction_wedge,
      Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,Fin.cons_zero,
      Derivation.liftKaehlerDifferential_comp_D,map_smul,projection,
      exteriorPower.map_apply_ιMulti]
    exact congrArg (L.P a • ·) (congrArg (exteriorPower.ιMulti A 0) (funext fun i => Fin.elim0 i))

theorem affine_lie (n : ℕ) : AffineComparison.lie L.P L.onBase n = L.powerConnection n := by
  have h : ∀ D E : Connection K (AffineComparison.Rel A n), D.deriv = E.deriv → D = E := by
    rintro ⟨D,hD⟩ ⟨E,hE⟩ he
    change D = E at he
    subst E
    rfl
  exact h _ _ (affine_lie_deriv L n)

theorem spatial_derivative (x : AffineComparison.Rel A n) :
    deRhamDifferential (A := ℚ) n (spatialSection L.P L.onBase n x) =
      spatialSection L.P L.onBase (n+1) (deRhamDifferential (A := K) n x) +
      canonicalWedgeDz n (L.liePower n x) := by
  rw [← affine_lie_deriv L]
  exact lie_defect L.P L.onBase x

/-- The coefficient of dz in a restricted spatial lift. -/
def edge (n : ℕ) : AffineComparison.Rel A (n+1) →+ AffineComparison.Rel B n :=
  (normal Q.P n).toAddMonoidHom.comp
    ((pullForm (f.restrictScalars ℚ) (n+1)).toAddMonoidHom.comp
      (spatialSection L.P L.onBase (n+1)).toAddMonoidHom)

omit [IsScalarTower ℚ K B] in
theorem edge_apply (x : AffineComparison.Rel A (n+1)) :
    edge L Q f n x = normal Q.P n
      (pullForm (f.restrictScalars ℚ) (n+1) (spatialSection L.P L.onBase (n+1) x)) := rfl

omit [IsScalarTower ℚ K B] in
theorem projection_pull_spatial (x : AffineComparison.Rel A n) :
    projection n (pullForm (f.restrictScalars ℚ) n (spatialSection L.P L.onBase n x)) =
      pullForm f n x := by
  have h : projection n (pullForm (f.restrictScalars ℚ) n (spatialSection L.P L.onBase n x)) =
      pullForm f n (projection n (spatialSection L.P L.onBase n x)) :=
    LinearMap.congr_fun (baseProjection_natural (k := ℚ) f n) (spatialSection L.P L.onBase n x)
  rw [projection_spatialSection] at h
  exact h

theorem pull_spatial_zero (x : AffineComparison.Rel A 0) :
    pullForm (f.restrictScalars ℚ) 0 (spatialSection L.P L.onBase 0 x) =
      spatialSection Q.P Q.onBase 0 (pullForm f 0 x) := by
  apply (baseProjection_zero_bijective (k := ℚ) («K» := K) (A := B)).1
  change projection 0 _ = projection 0 _
  rw [projection_pull_spatial,projection_spatialSection]

theorem pull_spatial_succ (x : AffineComparison.Rel A (n+1)) :
    pullForm (f.restrictScalars ℚ) (n+1) (spatialSection L.P L.onBase (n+1) x) =
      spatialSection Q.P Q.onBase (n+1) (pullForm f (n+1) x) +
      canonicalWedgeDz n (edge L Q f n x) := by
  have h := decomposition Q.P Q.onBase
    (pullForm (f.restrictScalars ℚ) (n+1) (spatialSection L.P L.onBase (n+1) x))
  rw [projection_pull_spatial] at h
  exact h

/-- Compute the edge term using any absolute representative. -/
theorem edge_lift (w : Abs A (n+1)) :
    edge L Q f n (projection (n+1) w) =
      normal Q.P n (pullForm (f.restrictScalars ℚ) (n+1) w) - pullForm f n (normal L.P n w) := by
  have hz (y : AffineComparison.Rel A n) : pullForm (f.restrictScalars ℚ) (n+1) (canonicalWedgeDz n y) =
      canonicalWedgeDz n (pullForm f n y) :=
    LinearMap.congr_fun (canonicalWedgeDz_natural f n) y
  have h := congrArg (fun w => normal Q.P n (pullForm (f.restrictScalars ℚ) (n+1) w))
    (decomposition L.P L.onBase w)
  rw [map_add,map_add,hz,normal_dz Q.P Q.onBase] at h
  exact eq_sub_of_add_eq h.symm

variable {s : Finset K} {t : Finset A} {u : Finset B}

omit [IsScalarTower ℚ K A] in
private theorem normal_integral (hL : Stable s t L.P) {a : A} (ha : a ∈ chart s t)
    {v : Fin (n+1) → A} (hv : ∀ i, v i ∈ chart s t) :
    normal L.P n (a • exactWedge ℚ v) ∈ forms s t n := by
  rw [map_smul,normal,LinearMap.comp_apply,exactWedge,contraction_wedge,map_sum]
  apply coeff ha
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul,Derivation.liftKaehlerDifferential_comp_D,map_smul,
    projection,exteriorPower.map_apply_ιMulti]
  apply Submodule.smul_of_tower_mem
  apply coeff (hL _ (hv i))
  have h : KaehlerDifferential.map ℚ K A A ∘ i.removeNth (fun j => D ℚ A (v j)) =
      fun j => D K A (i.removeNth v j) := funext fun j => map_D ℚ K A A _
  rw [h]
  exact wedge (v := i.removeNth v) (fun j => hv (i.succAbove j))

/-- Integral edge correction along arbitrary chart maps. The local lifts
can be chosen independently. -/
theorem edge_integral (hf : Maps s t u f) (hL : Stable s t L.P) (hQ : Stable s u Q.P)
    {x : AffineComparison.Rel A (n+1)} (hx : x ∈ forms s t (n+1)) :
    edge L Q f n x ∈ forms s u n := by
  refine forms_induction (C := fun w => edge L Q f n w ∈ forms s u n) hx ?_ ?_ ?_
  · intro a ha v
    let b := Subtype.val ∘ v
    have hb (i) : b i ∈ chart s t := coord (v i).prop
    have h : projection (n+1) (a • exactWedge ℚ b) = a • exactWedge K b := by
      simp only [map_smul,projection,exactWedge,exteriorPower.map_apply_ιMulti,Function.comp_def,
        map_D,Algebra.algebraMap_self_apply]
    change edge L Q f n (a • exactWedge K b) ∈ _
    rw [← h,edge_lift,pull_exactWedge]
    exact sub_mem (normal_integral Q hQ (hf _ ha) (v := f ∘ b) (fun i => hf _ (hb i)))
      (pull hf (normal_integral L hL ha hb))
  · rw [map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

end
end BinomialPowerSums.KatzOrder
