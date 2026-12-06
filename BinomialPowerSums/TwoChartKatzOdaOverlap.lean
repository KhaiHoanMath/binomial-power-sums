import BinomialPowerSums.KaehlerLieCartan
import BinomialPowerSums.ParameterCotangent

/-! # The overlap term of the Katz–Oda boundary on a two-chart curve

Lifting a relative one-form to the absolute differentials using a parameter
vector field is only locally functorial. Pullback along a chart map changes
the lift by the contraction against the difference of the two vector fields,
times the differential of the parameter. On a Čech cocycle this computes the
overlap component of the boundary in absolute de Rham cohomology.
-/
namespace BinomialPowerSums.TwoChartKatzOda
open KaehlerDifferential RelativePeriodAlgebra ParameterCotangent TwoChartCartan KaehlerLie
open scoped KaehlerDifferential Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    [Algebra K A] [Algebra K B] [IsScalarTower ℚ K A] [IsScalarTower ℚ K B]

/-- The absolute lift of a relative one-form annihilating the chosen vector field. -/
def spatial (P : Lift K A) : Ω[A⁄K] →ₗ[A] Ω[A⁄ℚ] :=
  (spatialD A P.P P.onBase).liftKaehlerDifferential

@[simp] theorem spatial_D (P : Lift K A) (a : A) :
    spatial P (D K A a) = D ℚ A a - P.P a • dz A :=
  Derivation.liftKaehlerDifferential_comp_D _ _

theorem absoluteD (P : Lift K A) (a : A) :
    D ℚ A a = spatial P (D K A a) + P.P a • dz A := by
  rw [spatial_D,sub_add_cancel]

variable (f : A →ₐ[K] B) (P : Lift K A) (Q : Lift K B)

omit [IsScalarTower ℚ K A] [IsScalarTower ℚ K B] in
@[simp] theorem pull_dz :
    pull (f.restrictScalars ℚ) (dz A) = dz B := by
  rw [dz,pull_D]
  change D ℚ B (f (algebraMap K A RatFunc.X)) = _
  rw [f.commutes]
  rfl

/-- Absolute chart restriction changes the horizontal lift by a vertical contraction. -/
theorem pull_spatial (v : Ω[A⁄K]) :
    pull (f.restrictScalars ℚ) (spatial P v) =
      spatial Q (pull f v) - homotopy f P Q v • dz B := by
  have hv : v ∈ Submodule.span A (Set.range (D K A)) := (span_range_derivation K A) ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun w _ => pull (f.restrictScalars ℚ) (spatial P w) =
    spatial Q (pull f w) - homotopy f P Q w • dz B) ?_ (by simp) ?_ ?_ hv
  · rintro _ ⟨a,rfl⟩
    rw [spatial_D,map_sub,pull_smul,pull_dz,pull_D,pull_D,spatial_D,homotopy_D,sub_smul]
    change D ℚ B (f a) - f (P.P a) • dz B = _
    abel
  · intro v w _ _ hv hw
    simp only [map_add,add_smul,hv,hw]
    abel
  · intro a w _ hw
    rw [map_smul,pull_smul,hw,pull_smul,map_smul,homotopy_smul,smul_sub,smul_smul]
    rfl

variable (l r : A →ₐ[K] B) (L R : Lift K A) (O : Lift K B)

/-- For a relative cocycle, the absolute overlap differential is precisely
the negative of its Čech–Cartan parameter component times dt. -/
theorem cocycle_overlap (z : LinearMap.ker (coboundary l r)) :
    pull (r.restrictScalars ℚ) (spatial R z.val.2.1) -
      pull (l.restrictScalars ℚ) (spatial L z.val.1) - D ℚ B z.val.2.2 =
      -(O.P z.val.2.2 + homotopy r R O z.val.2.1 - homotopy l L O z.val.1) • dz B := by
  obtain ⟨⟨v,w,b⟩,hz⟩ := z
  change pull r w - pull l v - D K B b = 0 at hz
  change pull (r.restrictScalars ℚ) (spatial R w) - pull (l.restrictScalars ℚ) (spatial L v) -
    D ℚ B b = -(O.P b + homotopy r R O w - homotopy l L O v) • dz B
  have h := congrArg (spatial O) (sub_eq_zero.mp hz)
  rw [map_sub] at h
  rw [pull_spatial r R O,pull_spatial l L O,absoluteD O,← h,neg_smul,sub_smul,add_smul]
  abel

end
end BinomialPowerSums.TwoChartKatzOda
