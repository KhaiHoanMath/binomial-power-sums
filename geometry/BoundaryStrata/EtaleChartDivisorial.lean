import BoundaryStrata.EtaleChartCofinal
import BoundaryStrata.PrimeComponentEquation
import BinomialPowerSums.DivisorialLogEquations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Flat

/-! # The intrinsic divisorial lattice on the actual SNC charts

An active component restricts the reduced ideal of an irreducible closed
subset meeting the chosen chart. Its equation is prime in the section ring.
Étale flatness over the polynomial coordinates makes multiplication by each
equation injective, even on a disconnected chart. Consequently all regular
functions invertible on the punctured chart generate exactly the pole-weight
lattice computed from its finite list of component equations. -/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace KaehlerDifferential LogBoundary
open scoped ExteriorAlgebra Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X Y : Scheme} {ι : Type}
namespace SncChartAt
variable {f : Y ⟶ Spec (.of k)} {D : ι → Y.IdealSheafData} {y : Y} (C : SncChartAt f D y)
local instance : Algebra k C.Ring := C.algebra

/-- Every ordinary coordinate on the étale affine chart acts regularly. -/
theorem coordinate_regular (j : Fin C.dim) : IsLeftRegular (C.coords j) := by
  let P := MvPolynomial (Fin C.dim) k
  let := (MvPolynomial.aeval (R:=k) C.coords).toRingHom.toAlgebra
  have : Algebra.Etale P C.Ring := (etale_toAffineSpace_iff (C.ambient.1.ι ≫ f) C.U.2 C.coords).mp C.etale
  have h : IsSMulRegular C.Ring (algebraMap P C.Ring (MvPolynomial.X j)) :=
    (isLeftRegular_iff.mp (MvPolynomial.isRegular_X (R:=k) (n:=j)).left).of_flat
  have e : algebraMap P C.Ring (MvPolynomial.X j) = C.coords j := MvPolynomial.aeval_X C.coords j
  rw [e] at h
  exact isLeftRegular_iff.mpr h

private theorem parameter_ne_zero (i : C.Active) : C.parameters i ≠ 0 := by
  have : Nonempty C.U.1 := ⟨⟨C.center,C.center_mem⟩⟩
  have : Nontrivial C.Ring := Scheme.component_nontrivial _ _
  intro h
  have he := C.cotangent_coord (C.normal i)
  change C.cotangent (C.normal i) = KaehlerDifferential.D k C.Ring (C.parameters i) at he
  rw [h,map_zero] at he
  exact C.cotangent.ne_zero _ he

/-- On any restriction of a reduced irreducible component family, the
active chart equations are prime elements of the actual chart algebra. -/
theorem parameter_prime (g : Y ⟶ X) [IsOpenImmersion g] (Z : ι → Closeds X)
    (hZ : ∀ i, IsIrreducible (Z i : Set X)) (hD : ∀ i, D i = (vanishingIdeal (Z i)).comap g)
    (i : C.Active) : Prime (C.parameters i) := by
  let φ := C.ambient.1.ι ≫ g
  let V : X.affineOpens := ⟨φ ''ᵁ C.U.1,C.U.2.image_of_isOpenImmersion φ⟩
  have hc : C.center ∈ ((vanishingIdeal (Z i.1)).comap φ).support := by
    rw [show φ = C.ambient.1.ι ≫ g from rfl,comap_comp,← hD i.1]
    exact i.2
  have hc' := (mem_support_comap_iff_apply _ φ C.center).mp hc
  change φ C.center ∈ ((vanishingIdeal (Z i.1)).support : Set X) at hc'
  rw [coe_support_vanishingIdeal] at hc'
  have hV : ((Z i.1 : Set X) ∩ V.1).Nonempty :=
    ⟨φ C.center,hc',φ.apply_mem_image_iff.mpr C.center_mem⟩
  have hprime := componentIdeal_prime (Z i.1) V (hZ i.1) hV
  apply (Ideal.span_singleton_prime (C.parameter_ne_zero i)).mp
  change (Ideal.span {C.coords (C.normal i)}).IsPrime
  rw [← C.equations i,hD i.1,← comap_comp,ideal_comap_of_isOpenImmersion]
  exact Ideal.IsPrime.comap _

/-- Equality at all exterior degrees and pole weights, including degree
zero, for the intrinsic divisorial construction. -/
theorem divisorial_weights (ht : ∀ i, Prime (C.parameters i)) (n w : ℕ) :
    weight (K:=k) (A:=C.Ring) (divisorialUnit (A:=C.Ring) (S:=C.Punctured)) n w =
      weight (K:=k) (A:=C.Ring) C.units n w := by
  let := Fintype.ofInjective C.normal C.normal.injective
  have hp : (∏ i, C.parameters i) = C.product := (Finset.prod_map_toList Finset.univ C.parameters).symm
  have : IsLocalization.Away (∏ i, C.parameters i) C.Punctured := by
    rw [hp]
    exact inferInstanceAs (IsLocalization.Away C.product C.Punctured)
  have hu : equationUnit (S:=C.Punctured) C.parameters = C.units := by
    funext i
    apply Units.ext
    exact (equation_isUnit (S:=C.Punctured) C.parameters i).unit_spec.trans (componentUnit_val (S:=C.Punctured) C.parameters C.indices C.indices_all i).symm
  rw [← hu]
  exact divisorialWeight_eq_primeEquations_of_regular C.parameters ht (fun i => C.coordinate_regular (C.normal i)) n w

end SncChartAt
namespace ResolvedOpen
variable [CharZero k]
variable {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)

/-- The finite logarithmic lattice is the intrinsic divisorial lattice
on every adapted chart constructed inside every prescribed neighborhood. -/
theorem divisorial_weights_on_chart (W : R.sequence.last.Opens) {x : (W : Scheme)}
    (C : SncChartAt (W.ι ≫ R.toBase) (fun i : R.boundary.support.genericPoints =>
      (vanishingIdeal (Closeds.closure {(i : R.sequence.last)})).comap W.ι) x) (n w : ℕ) :
    letI := C.algebra
    weight (K:=k) (A:=C.Ring) (divisorialUnit (A:=C.Ring) (S:=C.Punctured)) n w =
      weight (K:=k) (A:=C.Ring) C.units n w := by
  let := C.algebra
  apply C.divisorial_weights
  exact C.parameter_prime W.ι (fun i => Closeds.closure {(i : R.sequence.last)})
    (fun _ => isIrreducible_singleton.closure) (fun _ => rfl)

end ResolvedOpen
end
end BinomialPowerSums.BoundaryResolution
