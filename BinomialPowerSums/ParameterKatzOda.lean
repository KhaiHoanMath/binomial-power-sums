import BinomialPowerSums.ParameterExterior

/-! # The affine Katz–Oda connecting map

Wedging on the left by the actual differential dz identifies the
kernel of the absolute-to-relative projection. For each closed relative
class, the connecting class of the de Rham exact sequence is obtained
by differentiating an absolute lift. On the polar chart this procedure
recovers coefficientwise parameter differentiation. -/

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

abbrev projection (k : ℕ) := exteriorPower.map k (KaehlerDifferential.map ℚ K S S)

/-- The lift of a spatial one-form given by the cotangent splitting. -/
def liftOne : Ω[S⁄K] →ₗ[S] Ω[S⁄ℚ] :=
  (split S P hP).symm.toLinearMap.comp (LinearMap.inl S Ω[S⁄K] S)

@[simp] theorem projection_liftOne (v : Ω[S⁄K]) :
    KaehlerDifferential.map ℚ K S S (liftOne P hP v) = v := by
  exact congrArg Prod.fst ((split S P hP).apply_symm_apply (v,0))

/-- Wedge dz on the left with lifted spatial one-forms, extended by the
universal property of the exterior power. -/
def wedgeDz (k : ℕ) : (⋀[S]^k Ω[S⁄K]) →ₗ[S] (⋀[S]^(k+1) Ω[S⁄ℚ]) :=
  exteriorPower.alternatingMapLinearEquiv
    (((exteriorPower.ιMulti S (k+1)).curryLeft (dz S)).compLinearMap (liftOne P hP))

@[simp] theorem wedgeDz_generator (v : Fin k → Ω[S⁄K]) :
    wedgeDz P hP k (exteriorPower.ιMulti S k v) =
      exteriorPower.ιMulti S (k+1) (Fin.cons (dz S) (liftOne P hP ∘ v)) := by
  rw [wedgeDz, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem tangent_dz (i : Fin d) : (absoluteFrame P hP b).coord i.succ (dz S) = 0 := by
  rw [← absoluteFrame_zero P hP b]
  simp [Module.Basis.coord_apply]

private theorem normal_dz : (absoluteFrame P hP b).coord 0 (dz S) = 1 := by
  rw [← absoluteFrame_zero P hP b]
  simp [Module.Basis.coord_apply]

/-- The canonical absolute-to-relative map kills every dz wedge. -/
@[simp] theorem projection_wedgeDz (w : ⋀[S]^k Ω[S⁄K]) :
    projection (S := S) (k+1) (wedgeDz P hP k w) = 0 := by
  have h : (projection (S := S) (k+1)).comp (wedgeDz P hP k) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPower.map (k+1) _ (wedgeDz P hP k (exteriorPower.ιMulti S k v)) = 0
    rw [wedgeDz_generator, exteriorPower.map_apply_ιMulti]
    apply (exteriorPower.ιMulti S (k+1)).map_coord_zero 0
    change KaehlerDifferential.map ℚ K S S (D ℚ S _) = _
    rw [KaehlerDifferential.map_D, Algebra.algebraMap_self_apply, Derivation.map_algebraMap]
  exact LinearMap.congr_fun h w

/-- Reading the first wedge coefficient inverts actual left multiplication by dz. -/
@[simp] theorem parameterCoefficient_wedgeDz (w : ⋀[S]^k Ω[S⁄K]) :
    parameterCoefficient P hP b (wedgeDz P hP k w) = w := by
  apply (formCoordinates b k).injective
  funext s
  simp only [parameterCoefficient, LinearEquiv.apply_symm_apply]
  let f := (LinearMap.proj (normalTuple s)).comp
    ((formCoordinates (absoluteFrame P hP b) (k+1)).toLinearMap.comp (wedgeDz P hP k))
  let g := (LinearMap.proj s).comp (formCoordinates b k).toLinearMap
  have he : f = g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change formCoordinates (absoluteFrame P hP b) (k+1) (wedgeDz P hP k (exteriorPower.ιMulti S k v))
      (normalTuple s) = formCoordinates b k (exteriorPower.ιMulti S k v) s
    rw [wedgeDz_generator, formCoordinates_wedge, formCoordinates_wedge, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hzero (i : Fin k) : (absoluteFrame P hP b).coord (normalTuple s i.succ)
        (Fin.cons (α := fun _ : Fin (k+1) => Ω[S⁄ℚ]) (dz S) (liftOne P hP ∘ v) 0) = 0 :=
      tangent_dz P hP b (s i)
    simp only [Matrix.of_apply, hzero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    change (-1:S)^0 * (absoluteFrame P hP b).coord 0 (dz S) * _ = _
    rw [pow_zero, normal_dz, one_mul, one_mul]
    congr 1
    ext i j
    change (absoluteFrame P hP b).coord (s j).succ (liftOne P hP (v i)) = _
    rw [absoluteFrame_spatial_coord, projection_liftOne]
    rfl
  exact LinearMap.congr_fun he w

/-- A form in the kernel of the canonical projection is uniquely a dz wedge. -/
theorem wedgeDz_parameterCoefficient (w : ⋀[S]^(k+1) Ω[S⁄ℚ]) (hw : projection (S := S) (k+1) w = 0) :
    wedgeDz P hP k (parameterCoefficient P hP b w) = w := by
  apply (formCoordinates (absoluteFrame P hP b) (k+1)).injective
  funext s
  obtain ⟨s,rfl⟩ | ⟨s,rfl⟩ := tuple_cases s
  · rw [← tangent_projection, ← tangent_projection]
    change formCoordinates b (k+1) (projection _ _) s = formCoordinates b (k+1) (projection _ _) s
    rw [projection_wedgeDz, hw]
  · have h := congrArg (fun a => formCoordinates b k a s)
      (parameterCoefficient_wedgeDz P hP b (parameterCoefficient P hP b w))
    simpa only [parameterCoefficient, LinearEquiv.apply_symm_apply] using h

include b in
/-- Exactness in the middle degree of the absolute-to-relative de Rham sequence. -/
theorem projection_eq_zero_iff (w : ⋀[S]^(k+1) Ω[S⁄ℚ]) :
    projection (S := S) (k+1) w = 0 ↔ ∃ v, wedgeDz P hP k v = w := by
  constructor
  · exact fun hw => ⟨_, wedgeDz_parameterCoefficient P hP b w hw⟩
  · rintro ⟨v,rfl⟩
    exact projection_wedgeDz P hP v

include b in
/-- The short exact sequence of Kähler exterior powers in positive
degree, with dz on the left and the canonical change of base on the right. -/
theorem cotangent_short_exact (k : ℕ) :
    Function.Injective (wedgeDz P hP k) ∧
      Function.Exact (wedgeDz P hP k) (projection (S := S) (k+1)) ∧
      Function.Surjective (projection (S := S) (k+1)) := by
  refine ⟨fun x y h => ?_, fun w => projection_eq_zero_iff P hP b w, fun w => ⟨liftForm P hP b w, projection_liftForm P hP b w⟩⟩
  simpa only [parameterCoefficient_wedgeDz] using congrArg (parameterCoefficient P hP b) h

/-- The canonical projection commutes with exterior differentiation. -/
theorem projection_d (w : ⋀[S]^k Ω[S⁄ℚ]) :
    projection (S := S) (k+1) (frameExteriorD (absoluteFrame P hP b) k w) =
      frameExteriorD b k (projection (S := S) k w) := by
  apply (formCoordinates b (k+1)).injective
  funext s
  rw [tangent_projection P hP b, frameExteriorD_coords, tangent_d, frameExteriorD_coords]
  rw [show (fun t => formCoordinates (absoluteFrame P hP b) k w (tangentTuple t)) =
    formCoordinates b k (projection k w) from funext (fun t => (tangent_projection P hP b w t).symm)]

/-- The dz wedge is a cochain map from the shifted relative complex,
whose differential has the opposite sign. -/
theorem d_wedgeDz (v : ⋀[S]^k Ω[S⁄K]) :
    frameExteriorD (absoluteFrame P hP b) (k+1) (wedgeDz P hP k v) =
      -(wedgeDz P hP (k+1) (frameExteriorD b k v)) := by
  have hz : projection (S := S) (k+2)
      (frameExteriorD (absoluteFrame P hP b) (k+1) (wedgeDz P hP k v)) = 0 := by
    rw [projection_d, projection_wedgeDz, map_zero]
  rw [← wedgeDz_parameterCoefficient P hP b _ hz, katzOda_any_lift]
  change wedgeDz P hP (k+1) (parameterAction P b (projection _ _) - _) = _
  rw [projection_wedgeDz, parameterCoefficient_wedgeDz]
  have h : parameterAction P b (0 : ⋀[S]^(k+1) Ω[S⁄K]) = 0 := by
    apply (formCoordinates b (k+1)).injective
    simp [parameterAction]
    rfl
  rw [h, zero_sub, map_neg]

/-- The absolute derivative of the canonical lift of a relative cocycle
is dz wedged with its parameter derivative. This is the connecting
homomorphism evaluated on that lift in every degree. -/
theorem katzOda_closed (v : ⋀[S]^k Ω[S⁄K]) (hv : frameExteriorD b k v = 0) :
    frameExteriorD (absoluteFrame P hP b) k (liftForm P hP b v) =
      wedgeDz P hP k (parameterAction P b v) := by
  have hz : projection (S := S) (k+1) (frameExteriorD (absoluteFrame P hP b) k (liftForm P hP b v)) = 0 := by
    rw [projection_d, projection, projection_liftForm, hv]
  rw [← wedgeDz_parameterCoefficient P hP b _ hz, katzOda_liftForm]

end
end BinomialPowerSums.ParameterCotangent
