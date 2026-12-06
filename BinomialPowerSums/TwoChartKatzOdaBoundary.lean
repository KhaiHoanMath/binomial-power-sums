import BinomialPowerSums.TwoChartKatzOdaLocal

/-! # The Čech–de Rham Katz–Oda boundary in degree one

Lift the two relative one-forms of a Čech cocycle to absolute one-forms
and keep its overlap function. The absolute Čech–de Rham differential has
two chart components and an overlap component. Taking their parameter
coefficients, with the total-complex sign on the overlap, gives exactly the
previously constructed Čech connection on its cocycle representatives.
-/
namespace BinomialPowerSums.TwoChartKatzOda
open KaehlerDifferential RelativePeriodAlgebra ParameterCotangent KaehlerLie TwoChartCartan
open scoped KaehlerDifferential Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    [Algebra K A] [Algebra K B] [IsScalarTower ℚ K A] [IsScalarTower ℚ K B]

variable (l r : A →ₐ[K] B) (L R : Lift K A) (O : Lift K B)

/-- Parameter coefficient of the actual absolute total differential of a
lifted relative cocycle in the two-chart cochain complex. -/
def boundaryCoefficient (z : LinearMap.ker (coboundary l r)) : C₁ K A B :=
  (coefficient L (absoluteDerivative (spatial L z.val.1)),
   coefficient R (absoluteDerivative (spatial R z.val.2.1)),
   -(coordinates B O.P (pull (r.restrictScalars ℚ) (spatial R z.val.2.1) -
     pull (l.restrictScalars ℚ) (spatial L z.val.1) - D ℚ B z.val.2.2)).2)

variable (hl : ∀ a, l (L.P a)=O.P (l a))
include hl in
omit [Algebra ℚ A] [Algebra ℚ B] [IsScalarTower ℚ K A] [IsScalarTower ℚ K B] in
private theorem left_homotopy (v : Ω[A⁄K]) : homotopy l L O v = 0 := by
  have hv : v ∈ Submodule.span A (Set.range (D K A)) := (span_range_derivation K A) ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun w _ => homotopy l L O w = 0) ?_ (map_zero _) ?_ ?_ hv
  · rintro _ ⟨a,rfl⟩
    rw [homotopy_D,hl,sub_self]
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,add_zero]
  · intro a w _ hw
    rw [homotopy_smul,hw,mul_zero]

/-- The Katz–Oda boundary computed on absolute lifts agrees term by term
with the Lie derivative and the overlap contraction in the Čech connection. -/
theorem boundaryCoefficient_eq (u : Ω[A⁄K]) (hu : Submodule.span A {u}=⊤)
    (z : LinearMap.ker (coboundary l r)) :
    boundaryCoefficient l r L R O z =
      (cechLifts l r L R O hl u hu).degreeOne.deriv z.val := by
  apply Prod.ext (coefficient_spatial L z.val.1)
  apply Prod.ext (coefficient_spatial R z.val.2.1)
  change -(coordinates B O.P _).2 = O.P z.val.2.2 + homotopy r R O z.val.2.1
  rw [cocycle_overlap,left_homotopy l L O hl,map_smul,coordinates_dz B O.P O.onBase]
  simp

end
end BinomialPowerSums.TwoChartKatzOda
