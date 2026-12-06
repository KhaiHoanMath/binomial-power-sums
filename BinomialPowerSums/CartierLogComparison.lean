import BinomialPowerSums.CartierLogLocalization
import BinomialPowerSums.LogBoundaryPoleOrder
import BinomialPowerSums.LogBoundaryCohomology

/-! # Local logarithmic comparison for one smooth boundary equation

On the complement of a boundary parameter in a closed ambient Kähler
coframe, integration along the normal field removes all excess poles.
The algebra and the divisor may be arbitrary; the ambient coframe starts
with the differential of the boundary parameter. -/

namespace BinomialPowerSums.CartierLogLocalization
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
variable {K A S : Type*} [Field K] [CharZero K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
variable [Algebra A S] [IsScalarTower K A S] {d : ℕ} {t : A} [IsLocalization.Away t S]
variable (b : Module.Basis (Fin (d+1)) A Ω[A⁄K]) (hb : b 0 = D K A t)
variable (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))

local notation "B" => logBasis (S:=S) (t:=t) b
local notation "V" => frameDerivative B 0
local notation "u" => equation (S:=S) t
local notation "v" => (fun _ : Unit => u)

include hb

omit [CharZero K] in
private theorem normal_equation : V (u:S) = u := by
  have hz : frameDerivative b 0 t = 1 := by
    change b.coord 0 (D K A t) = 1
    rw [← hb]
    simp [Module.Basis.coord_apply]
  calc
    V (u:S) = V (algebraMap A S t) := congrArg V (equation_val t)
    _ = (u:S) * algebraMap A S (frameDerivative b 0 t) := normal_field b t
    _ = u := by rw [hz,map_one,mul_one]

omit [CharZero K] in
private theorem normal_tangent : TangentToBoundary (A:=A) V v where
  regular a := ⟨t * frameDerivative b 0 a,by rw [map_mul,normal_field,equation_val]⟩
  logarithmic _ := ⟨1,by rw [map_one,one_mul]; exact normal_equation b hb⟩

include hc

/-- Every closed form of positive degree on the complement has a
logarithmic representative on the ambient affine chart. -/
theorem logarithmic_representative (n : ℕ) (x : LogBoundary.form (K:=K) (S:=S) (n+1))
    (hx : frameExteriorD B (n+1) x = 0) :
    ∃ y ∈ weight (A:=A) v (n+1) 1, frameExteriorD B (n+1) y = 0 ∧
      ∃ z, frameExteriorD B n z = x-y := by
  exact PoleOrder.chart_logarithmic_representative t u (equation_val t).symm B (logBasis_closed b hb hc)
    V (logBasis_closed b hb hc 0) (normal_equation b hb) (fun a => ⟨_,normal_field b a⟩)
    v (normal_tangent b hb) n 1 (weight_iff_regular_coefficients b hb 1 (by decide)) x hx

/-- A meromorphic primitive of positive degree of a logarithmic form
may be replaced by a logarithmic primitive. -/
theorem logarithmic_primitive (n : ℕ) (x : LogBoundary.form (K:=K) (S:=S) (n+1))
    (hx : frameExteriorD B (n+1) x ∈ weight (A:=A) v (n+2) 1) :
    ∃ y ∈ weight (A:=A) v (n+1) 1, frameExteriorD B (n+1) y = frameExteriorD B (n+1) x := by
  exact PoleOrder.chart_logarithmic_primitive t u (equation_val t).symm B (logBasis_closed b hb hc)
    V (logBasis_closed b hb hc 0) (normal_equation b hb) (fun a => ⟨_,normal_field b a⟩)
    v (normal_tangent b hb) n 1 (weight_iff_regular_coefficients b hb 1 (by decide)) x hx

/-- In degree zero, a meromorphic function with logarithmic differential
is already regular. This includes both closed functions and the
primitives of exact logarithmic one-forms. -/
theorem logarithmic_function (x : LogBoundary.form (K:=K) (S:=S) 0)
    (hx : frameExteriorD B 0 x ∈ weight (A:=A) v 1 1) : x ∈ weight (A:=A) v 0 1 := by
  exact PoleOrder.chart_logarithmic_function t u (equation_val t).symm B (logBasis_closed b hb hc)
    V (logBasis_closed b hb hc 0) (normal_equation b hb) (fun a => ⟨_,normal_field b a⟩)
    v (normal_tangent b hb) 1 (weight_iff_regular_coefficients b hb 1 (by decide)) x hx

/-- Inclusion induces the local de Rham comparison on positive-degree
cohomology of an adapted principal chart. -/
def comparison (n : ℕ) :
    subcomplexCohom (frameExteriorD B n) (frameExteriorD B (n+1))
      (weightSpace (A:=A) v n 1) (weightSpace (A:=A) v (n+1) 1) ≃ₗ[K]
      FaceStratumCech.LinearCohom (frameExteriorD B n) (frameExteriorD B (n+1)) := by
  apply inclusionCohomEquiv
  · exact logarithmic_representative b hb hc n
  · intro x hx _ z hz
    cases n with
    | zero => exact ⟨z,logarithmic_function b hb hc z (hz.symm ▸ hx),hz⟩
    | succ n =>
      obtain ⟨w,hw,he⟩ := logarithmic_primitive b hb hc n z (hz.symm ▸ hx)
      exact ⟨w,hw,he.trans hz⟩

end
end BinomialPowerSums.CartierLogLocalization
