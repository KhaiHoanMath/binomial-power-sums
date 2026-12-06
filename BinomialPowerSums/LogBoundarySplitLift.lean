import BinomialPowerSums.LogBoundaryLaurentLift
import BinomialPowerSums.LogBoundaryGradedHomotopy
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

/-- The coefficientwise lift restricts to each logarithmic weight. -/
def weightLie (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (n w : ℕ) : weightSpace (K:=K) (A:=P) (divisorEquation A) (n+1) w →+
      weightSpace (K:=K) (A:=P) (divisorEquation A) (n+1) w where
  toFun x := ⟨_,laurentLie_weight b δ n w x.1 x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The additive action on pole-weight classes, in residue coordinates. -/
def gradedLie (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A) (n : ℕ) :
    weightGraded (K:=K) (A:=P) (divisorEquation A) (n+1) 0 →+
      weightGraded (K:=K) (A:=P) (divisorEquation A) (n+1) 0 :=
  (gradedResidueEquiv b n).symm.toLinearMap.toAddMonoidHom.comp
    ((frameLie b δ n).comp (gradedResidueEquiv b n).toLinearMap.toAddMonoidHom)

/-- The graded action on each class is induced by the genuine Laurent
Lie derivative of its logarithmic representative. -/
theorem gradedLie_mk (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A) (n : ℕ)
    (x : weightSpace (K:=K) (A:=P) (divisorEquation A) (n+1) 1) :
    gradedLie b δ n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (weightLie b δ n 1 x) := by
  apply (gradedResidueEquiv b n).injective
  change (gradedResidueEquiv b n) ((gradedResidueEquiv b n).symm _) = residue b n _
  rw [LinearEquiv.apply_symm_apply]
  exact (residue_laurentLie b δ n x.1).symm

/-- Poincaré residue intertwines the induced action and the divisor lift. -/
theorem gradedResidueEquiv_horizontal (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (hδ : ∀ i, Function.Commute δ (frameDerivative b i)) (n : ℕ)
    (x : weightGraded (K:=K) (A:=P) (divisorEquation A) (n+1) 0) :
    gradedResidueEquiv b n (gradedLie b δ n x) =
      (LiftAction.ofCommuting b δ hδ).act n (gradedResidueEquiv b n x) :=
  (gradedResidueEquiv b n).apply_symm_apply _

private theorem residue_regular (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ)
    (x : ⋀[L]^(n+1) Ω[L⁄K]) (hx : x ∈ weight (A:=P) (divisorEquation A) (n+1) 0) : residue b n x = 0 := by
  apply (formCoordinates b n).injective
  exact ((residue_coeff b n x).trans (((weight_iff_expanded b n 0 x).mp hx).2 rfl)).trans
    (formCoordinates b n).map_zero.symm

/-- For any tangent change of the parameter lift, the two connections on
the residue of a cocycle differ by an actual coboundary on the divisor. -/
theorem residue_tangentLift_boundary (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (δ : Derivation R A A) (hδ : ∀ i, Function.Commute δ (frameDerivative b i))
    (Q : Derivation R L L) (M : LiftAction (orderedFrame b) Q)
    (h : ∀ z : K, Q (algebraMap K L z) = laurentLift δ (algebraMap K L z))
    (hv : TangentToBoundary (A:=P) (verticalDifference Q (laurentLift δ) h) (divisorEquation A))
    (n : ℕ) (x : ⋀[L]^(n+2) Ω[L⁄K]) (hx : x ∈ weight (A:=P) (divisorEquation A) (n+2) 1)
    (hc : frameExteriorD (orderedFrame b) (n+2) x ∈ weight (A:=P) (divisorEquation A) (n+3) 0) :
    ∃ y : ⋀[A]^n Ω[A⁄K], frameExteriorD b n y =
      residue b (n+1) (M.act (n+2) x) - (LiftAction.ofCommuting b δ hδ).act (n+1) (residue b (n+1) x) := by
  let F := LiftAction.ofCommuting (orderedFrame b) (laurentLift δ) (laurentLift_commutes b δ hδ)
  obtain ⟨y,_,hy⟩ := lifts_agree_mod_lower (orderedFrame_commutes b hb) M F h
    (divisorEquation A) hv (n+1) 0 x hx hc
  have he := residue_regular b (n+1) _ hy
  rw [map_sub,map_sub,residue_d] at he
  change _ - residue b (n+1) (frameLie (orderedFrame b) (laurentLift δ) (n+2) x) - _ = 0 at he
  rw [residue_laurentLie] at he
  refine ⟨-residue b n y,?_⟩
  rw [map_neg]
  exact (sub_eq_zero.mp he).symm

section Differential
open PeriodSubquotient
variable [Differential K]

/-- A derivation extending the differential-field derivation gives a
connection on the divisor's exterior forms in a commuting frame. -/
def divisorConnection (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (hδ : ∀ i, Function.Commute δ (frameDerivative b i))
    (hk : ∀ z : K, δ (algebraMap K A z) = algebraMap K A (Differential.deriv z)) (n : ℕ) :
    Connection K (⋀[A]^n Ω[A⁄K]) where
  deriv := (LiftAction.ofCommuting b δ hδ).act n
  leibniz z x := by
    rw [← IsScalarTower.algebraMap_smul A z,(LiftAction.ofCommuting b δ hδ).leibniz,hk,
      IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]

/-- The connection on the intrinsic weight quotient, induced by the
coefficientwise lift on Laurent Kähler representatives. -/
def gradedConnection (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (hδ : ∀ i, Function.Commute δ (frameDerivative b i))
    (hk : ∀ z : K, δ (algebraMap K A z) = algebraMap K A (Differential.deriv z)) (n : ℕ) :
    Connection K (weightGraded (K:=K) (A:=P) (divisorEquation A) (n+1) 0) where
  deriv := gradedLie b δ n
  leibniz z x := by
    apply (gradedResidueEquiv b n).injective
    rw [gradedResidueEquiv_horizontal b δ hδ,(gradedResidueEquiv b n).map_add,
      (gradedResidueEquiv b n).map_smul,(gradedResidueEquiv b n).map_smul,
      (gradedResidueEquiv b n).map_smul,gradedResidueEquiv_horizontal b δ hδ]
    exact (divisorConnection b δ hδ hk n).leibniz z _

/-- Poincaré residue intertwines the actual differential-module
connections on the logarithmic associated graded and on the divisor. -/
theorem gradedConnection_horizontal (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (hδ : ∀ i, Function.Commute δ (frameDerivative b i))
    (hk : ∀ z : K, δ (algebraMap K A z) = algebraMap K A (Differential.deriv z)) (n : ℕ) :
    (gradedConnection b δ hδ hk n).Horizontal (divisorConnection b δ hδ hk n) (gradedResidueEquiv b n).toLinearMap :=
  gradedResidueEquiv_horizontal b δ hδ n

end Differential

end
end BinomialPowerSums.LogBoundary.SplitDivisor
