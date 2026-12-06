import BoundaryStrata.EtaleChartDivisorial
import BinomialPowerSums.CartierCrossingQuasiIso
import BinomialPowerSums.DivisorialRingWeight

/-! # Universal de Rham comparison on the resolved affine charts

The source is the complex of logarithmic lattices for the component equations.
The target is the ordinary universal de Rham complex of the localized ring,
whose spectrum is the pullback of the original stratum on this chart. -/

namespace BinomialPowerSums.BoundaryResolution.SncChartAt
open AlgebraicGeometry CategoryTheory KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme} {ι : Type}
variable {f : X ⟶ Spec (.of k)} {D : ι → X.IdealSheafData} {x : X} (C : SncChartAt f D x)
local instance : Algebra k C.Ring := C.algebra

private theorem commutes (i j : Fin C.dim) :
    Function.Commute (frameDerivative C.cotangent i) (frameDerivative C.cotangent j) :=
  CartierFrameResidue.exactFrame_commutes C.cotangent C.coords C.cotangent_coord i j

/-- The universal differential preserves every pole weight on the actual chart. -/
theorem stable (q w : ℕ) (a : ⋀[C.Punctured]^q Ω[C.Punctured⁄k]) (ha : a ∈ weight (A:=C.Ring) C.units q w) :
    deRhamDifferential (A:=k) q a ∈ weight (A:=C.Ring) C.units (q+1) w :=
  CartierCrossing.universal_weight_stable (K:=k) (A:=C.Ring) (S:=C.Punctured)
    C.normal C.cotangent C.parameters (fun i => C.cotangent_coord (C.normal i)) C.commutes C.indices C.indices_all q w a ha

/-- The actual chain map of the logarithmic comparison, with inclusion of
the logarithmic lattice as its component in each degree. -/
abbrev inclusion :=
  CartierCrossing.latticeInclusion (K:=k) (A:=C.Ring) C.units C.dim (fun q => C.stable q C.dim)

set_option maxHeartbeats 800000 in
theorem inclusion_quasiIso [CharZero k] : QuasiIso C.inclusion :=
  CartierCrossing.canonical_quasiIso (K:=k) (A:=C.Ring) (S:=C.Punctured)
    C.normal C.cotangent C.parameters (fun i => C.cotangent_coord (C.normal i)) C.commutes C.indices C.indices_nodup C.indices_all


/-- The generator subspace used by the sheaf on this chart is precisely
the logarithmic subspace used by the universal inclusion. -/
theorem ringWeight_eq (hp : ∀ i, Prime (C.parameters i)) (n w : ℕ) :
    DivisorialLog.ringWeight (IsScalarTower.toAlgHom k C.Ring C.Punctured) n w =
      weightSpace (K:=k) (A:=C.Ring) C.units n w := by
  rw [DivisorialLog.ringWeight_toAlgHom]
  exact congrArg (Submodule.restrictScalars k) (C.divisorial_weights hp n w)

/-- On a chart of reduced prime components, every regular function which
becomes a unit on the open may be used as a logarithmic generator. -/
theorem divisorial_stable (hp : ∀ i, Prime (C.parameters i)) (q w : ℕ) (a : ⋀[C.Punctured]^q Ω[C.Punctured⁄k])
    (ha : a ∈ weight (A:=C.Ring) (divisorialUnit (A:=C.Ring) (S:=C.Punctured)) q w) :
    deRhamDifferential (A:=k) q a ∈ weight (A:=C.Ring) (divisorialUnit (A:=C.Ring) (S:=C.Punctured)) (q+1) w := by
  rw [C.divisorial_weights hp] at ha ⊢
  exact C.stable q w a ha

abbrev divisorialInclusion (hp : ∀ i, Prime (C.parameters i)) :=
  CartierCrossing.latticeInclusion (K:=k) (A:=C.Ring) (divisorialUnit (A:=C.Ring) (S:=C.Punctured)) C.dim
    (fun q => C.divisorial_stable hp q C.dim)

set_option maxHeartbeats 800000 in
theorem divisorialInclusion_quasiIso [CharZero k] (hp : ∀ i, Prime (C.parameters i)) :
    QuasiIso (C.divisorialInclusion hp) := by
  apply (CartierCrossing.latticeInclusion_congr C.units C.dim (fun q => C.stable q C.dim)
    _ C.dim (fun q => C.divisorial_stable hp q C.dim) (fun q => (C.divisorial_weights hp q C.dim).symm)).mp
  exact C.inclusion_quasiIso

end
end BinomialPowerSums.BoundaryResolution.SncChartAt

namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j]
  {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)
variable (W : R.sequence.last.Opens) {x : (W : Scheme)}
variable (C : SncChartAt (W.ι ≫ R.toBase) (fun i : R.boundary.support.genericPoints =>
  (vanishingIdeal (Closeds.closure {(i : R.sequence.last)})).comap W.ι) x)

/-- Each chosen normal parameter generates the restriction of a reduced
irreducible component of the very resolution used in the period reduction. -/
theorem chartParameters_prime (i : C.Active) : Prime (C.parameters i) :=
  C.parameter_prime W.ι (fun η => Closeds.closure {(η : R.sequence.last)})
    (fun _ => isIrreducible_singleton.closure) (fun _ => rfl) i

/-- The global sheaf generator and the coframe lattice coincide on each
cofinal affine localization chart of the selected period model. -/
theorem chartGenerator_eq (n w : ℕ) :
    letI := C.algebra
    DivisorialLog.ringWeight (IsScalarTower.toAlgHom k C.Ring C.Punctured) n w =
      LogBoundary.weightSpace (K:=k) (A:=C.Ring) C.units n w :=
  C.ringWeight_eq (R.chartParameters_prime W C) n w

/-- Comparison for the intrinsic divisorial complex on an adapted chart in
any prescribed neighborhood of the chosen point of the resolved stratum. -/
theorem chartDivisorialComparison [CharZero k] : QuasiIso (C.divisorialInclusion (R.chartParameters_prime W C)) :=
  C.divisorialInclusion_quasiIso (R.chartParameters_prime W C)

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen
