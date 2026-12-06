import BinomialPowerSums.LogBoundaryLaurentLift
import BinomialPowerSums.LogBoundarySplitWeights

/-! # Parameter differentiation on a split Laurent chart

A derivation of the base extends along the punctured product with the line
by killing its coordinate. On the logarithmic frame the resulting Lie
derivative differentiates the coefficients of each Laurent monomial. -/

namespace BinomialPowerSums.LogBoundary.SplitDivisor
noncomputable section
open KaehlerDifferential ProductLogResidue ProductLogResidue.SplitLaurent LaurentPolynomial
open scoped TensorProduct Polynomial ExteriorAlgebra LaurentPolynomial Classical
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
local notation "L" => A[T;T⁻¹]

variable {K : Type*} [Field K] [Algebra K A] {d : ℕ}
local notation "P" => Polynomial A
local instance : IsScalarTower A P L := IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.toLaurent_C x).symm)
local instance : IsScalarTower K P L :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K A P, ← IsScalarTower.algebraMap_apply A P L,
      ← IsScalarTower.algebraMap_apply K A L]

private theorem expanded_lie_tangent (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (n : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) (e : ℤ) (s : Fin (n+1) ↪o Fin d) :
    (expanded b n (frameLie (orderedFrame b) (laurentLift δ) (n+1) x)).1 e s =
      δ ((expanded b n x).1 e s) := by
  change (formCoordinates (orderedFrame b) (n+1) _ (tangentTuple s)).coeff e =
    δ ((formCoordinates (orderedFrame b) (n+1) x (tangentTuple s)).coeff e)
  rw [frameLie_coeff,laurentLift_coeff]

private theorem expanded_lie_normal (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (n : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) (e : ℤ) (s : Fin n ↪o Fin d) :
    (expanded b n (frameLie (orderedFrame b) (laurentLift δ) (n+1) x)).2 e s =
      δ ((expanded b n x).2 e s) := by
  change (formCoordinates (orderedFrame b) (n+1) _ (normalTuple s)).coeff e =
    δ ((formCoordinates (orderedFrame b) (n+1) x (normalTuple s)).coeff e)
  rw [frameLie_coeff,laurentLift_coeff]

/-- Applying the base lift in the product frame preserves every intrinsic pole weight. -/
theorem laurentLie_weight (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (n w : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) (hx : x ∈ weight (A:=P) (divisorEquation A) (n+1) w) :
    frameLie (orderedFrame b) (laurentLift δ) (n+1) x ∈ weight (A:=P) (divisorEquation A) (n+1) w := by
  rw [weight_iff_expanded b] at hx ⊢
  refine ⟨fun e he => ⟨?_,?_⟩,fun h => ?_⟩
  · funext s
    rw [expanded_lie_tangent,(hx.1 e he).1]
    exact map_zero δ
  · funext s
    rw [expanded_lie_normal,(hx.1 e he).2]
    exact map_zero δ
  · funext s
    rw [expanded_lie_normal,hx.2 h]
    exact map_zero δ

/-- Differentiating a logarithmic Laurent form and then taking residue
differentiates the actual exterior form on the zero section. -/
theorem residue_laurentLie (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (n : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) :
    residue b n (frameLie (orderedFrame b) (laurentLift δ) (n+1) x) =
      frameLie b δ n (residue b n x) := by
  apply (formCoordinates b n).injective
  funext s
  rw [residue_coeff,expanded_lie_normal,frameLie_coeff,residue_coeff]

end
end BinomialPowerSums.LogBoundary.SplitDivisor
