import BinomialPowerSums.ParameterCotangent
import BinomialPowerSums.SplitLaurentDifferential

/-! # Absolute differentiation and the parameter connection

In the splitting determined by a lift of d/dz the first absolute
one-form is dz. On a lift with no dz component, the tangential part of
the absolute exterior derivative is the relative exterior derivative.
Its dz coefficient is coefficientwise parameter differentiation. Changing
the lift of a closed form changes this coefficient by a relative boundary.
-/

namespace BinomialPowerSums.ParameterCotangent

noncomputable section
open KaehlerDifferential RelativeTopDeRham RelativePeriodAlgebra ProductLogResidue.SplitLaurent
open scoped Classical ExteriorAlgebra
attribute [local instance 2000] Ring.toIntAlgebra
local notation "K" => RatFunc ℚ
variable {d k : ℕ} {S : Type*} [CommRing S] [Algebra ℚ S] [Algebra K S] [IsScalarTower ℚ K S]
variable (P : Derivation ℤ S S)
variable (hP : ∀ r : K, P (algebraMap K S r) = algebraMap K S (rationalParameter.deriv r))
variable (b : Module.Basis (Fin d) S Ω[S⁄K])

/-- The absolute cotangent basis with dz first and the lifted spatial forms after it. -/
def absoluteFrame : Module.Basis (Fin (d+1)) S Ω[S⁄ℚ] :=
  (((b.prod (Module.Basis.singleton Unit S)).map (split S P hP).symm).reindex
    (Equiv.optionEquivSumPUnit (Fin d)).symm).reindex (finSuccEquiv d).symm

theorem absoluteFrame_parameter (a : S) :
    frameDerivative (absoluteFrame P hP b) 0 a = P a := by
  change (absoluteFrame P hP b).repr (D ℚ S a) 0 = P a
  simp only [absoluteFrame, Module.Basis.repr_reindex_apply, Equiv.symm_symm, finSuccEquiv_zero,
    Equiv.optionEquivSumPUnit_none, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, split_D, Module.Basis.prod_repr_inr, Module.Basis.singleton_repr]

theorem absoluteFrame_spatial (i : Fin d) (a : S) :
    frameDerivative (absoluteFrame P hP b) i.succ a = frameDerivative b i a := by
  change (absoluteFrame P hP b).repr (D ℚ S a) i.succ = b.repr (D K S a) i
  simp only [absoluteFrame, Module.Basis.repr_reindex_apply, Equiv.symm_symm, finSuccEquiv_succ,
    Equiv.optionEquivSumPUnit_some, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, split_D, Module.Basis.prod_repr_inl]

theorem absoluteFrame_commute
    (h : ∀ i, Function.Commute P (frameDerivative b i))
    (h' : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) :
    ∀ i j, Function.Commute (frameDerivative (absoluteFrame P hP b) i)
      (frameDerivative (absoluteFrame P hP b) j) := by
  intro i j a
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => simp only [absoluteFrame_parameter, absoluteFrame_spatial]; exact h j a
  | succ i =>
    induction j using Fin.cases with
    | zero => simp only [absoluteFrame_parameter, absoluteFrame_spatial]; exact (h i a).symm
    | succ j => simp only [absoluteFrame_spatial]; exact h' i j a

/-- The lift of the ordered spatial coefficients with vanishing dz terms. -/
def spatialLift (w : CoordinateForm d k S) : CoordinateForm (d+1) k S :=
  fun s => if h : ∃ t, tangentTuple t = s then w h.choose else 0

omit [Algebra ℚ S] [Algebra K S] [IsScalarTower ℚ K S] in
@[simp] theorem spatialLift_tangent (w : CoordinateForm d k S) (s : Fin k ↪o Fin d) :
    spatialLift w (tangentTuple s) = w s := by
  have h : ∃ t, tangentTuple t = tangentTuple s := ⟨s,rfl⟩
  rw [spatialLift, dif_pos h]
  congr 1
  apply DFunLike.ext
  intro i
  exact Fin.succ_injective _ (DFunLike.congr_fun h.choose_spec i)

omit [Algebra ℚ S] [Algebra K S] [IsScalarTower ℚ K S] in
@[simp] theorem spatialLift_normal (w : CoordinateForm d (k+1) S) (s : Fin k ↪o Fin d) :
    spatialLift w (normalTuple s) = 0 := by
  apply dif_neg
  rintro ⟨t,e⟩
  exact Fin.succ_ne_zero _ (DFunLike.congr_fun e 0)

/-- The component with no dz in the absolute derivative of any form. -/
theorem tangent_d (w : CoordinateForm (d+1) k S) (s : Fin (k+1) ↪o Fin d) :
    coordinateD (frameDerivative (absoluteFrame P hP b)) w (tangentTuple s) =
      coordinateD (frameDerivative b) (fun t => w (tangentTuple t)) s := by
  change (∑ i : Fin (k+1), (-1:ℤ)^i.val • frameDerivative (absoluteFrame P hP b) (s i).succ
    (w (omitDirection (tangentTuple s) i))) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [absoluteFrame_spatial]
  rfl

/-- On any lift in positive degree, the dz coefficient is the
parameter derivative of the tangential part minus the relative exterior
derivative of the original dz coefficient. -/
theorem normal_d (w : CoordinateForm (d+1) (k+1) S) (s : Fin (k+1) ↪o Fin d) :
    coordinateD (frameDerivative (absoluteFrame P hP b)) w (normalTuple s) =
      P (w (tangentTuple s)) - coordinateD (frameDerivative b) (fun t => w (normalTuple t)) s := by
  change (∑ i : Fin (k+2), (-1:ℤ)^i.val • frameDerivative (absoluteFrame P hP b) (normalTuple s i)
    (w (omitDirection (normalTuple s) i))) = _
  rw [Fin.sum_univ_succ]
  change (1:ℤ) • frameDerivative (absoluteFrame P hP b) 0 (w (omitDirection (normalTuple s) 0)) +
    (∑ i : Fin (k+1), (-1:ℤ)^(i.val+1) • frameDerivative (absoluteFrame P hP b) (s i).succ
      (w (omitDirection (normalTuple s) i.succ))) = _
  rw [one_smul, omit_normal_zero, absoluteFrame_parameter]
  change _ + _ = _ - ∑ i : Fin (k+1), (-1:ℤ)^i.val • frameDerivative b (s i) (w (normalTuple (omitDirection s i)))
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [omit_normal_succ, absoluteFrame_spatial, pow_succ]
  simp

/-- In every degree, the canonical lift reads off the chosen connection. -/
theorem normal_d_spatialLift (w : CoordinateForm d k S) (s : Fin k ↪o Fin d) :
    coordinateD (frameDerivative (absoluteFrame P hP b)) (spatialLift w) (normalTuple s) = P (w s) := by
  cases k with
  | zero =>
    change (∑ i : Fin 1, (-1:ℤ)^i.val • frameDerivative (absoluteFrame P hP b) (normalTuple s i)
      (spatialLift w (omitDirection (normalTuple s) i))) = _
    rw [Fin.sum_univ_one, omit_normal_zero, spatialLift_tangent]
    change (1:ℤ) • frameDerivative (absoluteFrame P hP b) 0 (w s) = _
    rw [one_smul, absoluteFrame_parameter]
  | succ k =>
    rw [normal_d, spatialLift_tangent]
    simp only [spatialLift_normal]
    rw [show (fun _ : Fin k ↪o Fin d => (0:S)) = 0 from rfl, map_zero, Pi.zero_apply, sub_zero]

/-- The absolute frame's first direction is the differential of z. -/
theorem absoluteFrame_zero : absoluteFrame P hP b 0 = dz S := by
  apply (split S P hP).injective
  rw [show split S P hP (dz S) = (0,1) from coordinates_dz S P hP]
  apply Prod.ext <;> simp [absoluteFrame]


theorem absoluteFrame_spatial_coord (i : Fin d) (w : Ω[S⁄ℚ]) :
    (absoluteFrame P hP b).coord i.succ w =
      b.coord i (KaehlerDifferential.map ℚ K S S w) := by
  change (absoluteFrame P hP b).repr w i.succ = b.repr _ i
  simp only [absoluteFrame, Module.Basis.repr_reindex_apply, Equiv.symm_symm, finSuccEquiv_succ,
    Equiv.optionEquivSumPUnit_some, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Module.Basis.prod_repr_inl]
  rfl

/-- The tangential part in the absolute frame is exactly the canonical
map of exterior powers induced by Ω(S/ℚ) → Ω(S/K). -/
theorem tangent_projection (w : ⋀[S]^k Ω[S⁄ℚ]) (s : Fin k ↪o Fin d) :
    formCoordinates b k (exteriorPower.map k (KaehlerDifferential.map ℚ K S S) w) s =
      formCoordinates (absoluteFrame P hP b) k w (tangentTuple s) := by
  let f := (LinearMap.proj s).comp ((formCoordinates b k).toLinearMap.comp
    (exteriorPower.map k (KaehlerDifferential.map ℚ K S S)))
  let g := (LinearMap.proj (tangentTuple s)).comp (formCoordinates (absoluteFrame P hP b) k).toLinearMap
  have he : f = g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change formCoordinates b k (exteriorPower.map k (KaehlerDifferential.map ℚ K S S)
      (exteriorPower.ιMulti S k v)) s = formCoordinates (absoluteFrame P hP b) k
      (exteriorPower.ιMulti S k v) (tangentTuple s)
    rw [exteriorPower.map_apply_ιMulti, formCoordinates_wedge, formCoordinates_wedge]
    congr 1
  exact LinearMap.congr_fun he w

/-- The lift of a relative exterior form having zero dz component. -/
def liftForm (w : ⋀[S]^k Ω[S⁄K]) : ⋀[S]^k Ω[S⁄ℚ] :=
  (formCoordinates (absoluteFrame P hP b) k).symm (spatialLift (formCoordinates b k w))

@[simp] theorem projection_liftForm (w : ⋀[S]^k Ω[S⁄K]) :
    exteriorPower.map k (KaehlerDifferential.map ℚ K S S) (liftForm P hP b w) = w := by
  apply (formCoordinates b k).injective
  funext s
  rw [tangent_projection P hP b, liftForm, LinearEquiv.apply_symm_apply, spatialLift_tangent]

/-- The coefficient of dz, where dz is placed first in the wedge. -/
def parameterCoefficient (w : ⋀[S]^(k+1) Ω[S⁄ℚ]) : ⋀[S]^k Ω[S⁄K] :=
  (formCoordinates b k).symm (fun s => formCoordinates (absoluteFrame P hP b) (k+1) w (normalTuple s))

/-- The frame derivative on relative exterior powers. -/
def parameterAction (w : ⋀[S]^k Ω[S⁄K]) : ⋀[S]^k Ω[S⁄K] :=
  (formCoordinates b k).symm fun s => P (formCoordinates b k w s)

/-- In every degree taking the dz coefficient of the absolute derivative
of the canonical lift produces the affine parameter action. -/
theorem katzOda_liftForm (w : ⋀[S]^k Ω[S⁄K]) :
    parameterCoefficient P hP b (frameExteriorD (absoluteFrame P hP b) k (liftForm P hP b w)) =
      parameterAction P b w := by
  apply (formCoordinates b k).injective
  simp only [parameterCoefficient, parameterAction, LinearEquiv.apply_symm_apply,
    frameExteriorD_coords, liftForm, normal_d_spatialLift]

/-- For an arbitrary absolute lift in positive degree, changing the
lift contributes the relative coboundary of its dz coefficient. -/
theorem katzOda_any_lift (w : ⋀[S]^(k+1) Ω[S⁄ℚ]) :
    parameterCoefficient P hP b (frameExteriorD (absoluteFrame P hP b) (k+1) w) =
      parameterAction P b (exteriorPower.map (k+1) (KaehlerDifferential.map ℚ K S S) w) -
        frameExteriorD b k (parameterCoefficient P hP b w) := by
  apply (formCoordinates b (k+1)).injective
  funext s
  simp only [parameterCoefficient, parameterAction, LinearEquiv.apply_symm_apply, frameExteriorD_coords,
    map_sub, Pi.sub_apply, tangent_projection P hP b, normal_d]

end
end BinomialPowerSums.ParameterCotangent
