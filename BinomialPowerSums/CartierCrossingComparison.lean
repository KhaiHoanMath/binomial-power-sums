import BinomialPowerSums.BoundaryProductUnits
import BinomialPowerSums.CartierCrossingFrame
import BinomialPowerSums.LogBoundaryCrossingPoles

/-! # Logarithmic de Rham comparison on a smooth normal-crossing chart

An ordinary closed ambient coframe containing the differentials of the
boundary parameters determines the logarithmic complex and its comparison
with the de Rham complex of the joint principal open. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
section Chosen
variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d) (b : Module.Basis (Fin d) A Ω[A⁄K])
variable (r : J → A) (u : J → Sˣ) (hr : ∀ i, algebraMap A S (r i) = (u i:S))
variable (hdt : ∀ i, b (normal i) = D K A (r i))
local notation "B" => logBasis p normal b u
local notation "V" => fun j => frameDerivative B (normal j)
include hr hdt

private theorem normal_equation (i j : J) : V i (u j:S) = if i=j then (u j:S) else 0 := by
  rw [← hr j,normal_field p normal b r u hr]
  change (u i:S) * algebraMap A S (b.coord (normal i) (D K A (r j))) = _
  rw [← hdt j,Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases e : i=j
  · subst j
    simp [hr]
  · simp [e]

private theorem normal_tangent (i : J) : TangentToBoundary (A:=A) (V i) u where
  regular a := ⟨r i * frameDerivative b (normal i) a,by rw [normal_field p normal b r u hr,map_mul,hr]⟩
  logarithmic j := by
    by_cases e : i=j
    · exact ⟨1,by simp [normal_equation p normal b r u hr hdt,e]⟩
    · exact ⟨0,by simp [normal_equation p normal b r u hr hdt,e]⟩

variable [CharZero K] (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
variable (ids : List J) (hn : ids.Nodup) (hp : algebraMap A S p = (PoleOrder.productEquation u ids:S))
include hc hn hp

/-- The inclusion of the intrinsic logarithmic forms on the chart
induces de Rham comparison in every positive degree. -/
def comparison (n : ℕ) :
    subcomplexCohom (frameExteriorD B n) (frameExteriorD B (n+1))
      (weightSpace (A:=A) u n d) (weightSpace (A:=A) u (n+1) d) ≃ₗ[K]
      FaceStratumCech.LinearCohom (frameExteriorD B n) (frameExteriorD B (n+1)) :=
  PoleOrder.affine_crossing_comparison u r hr p B (logBasis_closed p normal b r u hr hdt hc) V ids hn hp
    (fun i => by simp [normal_equation p normal b r u hr hdt])
    (fun i j he => by simp [normal_equation p normal b r u hr hdt,he])
    (fun i => logBasis_closed p normal b r u hr hdt hc (normal i))
    (fun i a => ⟨_,normal_field p normal b r u hr i a⟩) (normal_tangent p normal b r u hr hdt)
    d (weight_iff_regular p normal b r u hr hdt) n

/-- A degree-zero form on the open whose differential is logarithmic
is already in the intrinsic degree-zero chart lattice. -/
theorem logarithmic_function (x : form (K:=K) (S:=S) 0) (hx : frameExteriorD B 0 x∈weight (A:=A) u 1 d) :
    x∈weight (A:=A) u 0 d :=
  PoleOrder.affine_crossing_function u r hr p B (logBasis_closed p normal b r u hr hdt hc) V ids hn hp
    (fun i => by simp [normal_equation p normal b r u hr hdt])
    (fun i j he => by simp [normal_equation p normal b r u hr hdt,he])
    (fun i => logBasis_closed p normal b r u hr hdt hc (normal i))
    (fun i a => ⟨_,normal_field p normal b r u hr i a⟩) (normal_tangent p normal b r u hr hdt)
    d (weight_iff_regular p normal b r u hr hdt) x hx

/-- In degree zero the inclusion is an isomorphism on closed forms. -/
def comparisonZero :
    (weightSpace (A:=A) u 0 d).comap (LinearMap.ker (frameExteriorD B 0)).subtype ≃ₗ[K]
      LinearMap.ker (frameExteriorD B 0) := by
  let W := (weightSpace (A:=A) u 0 d).comap (LinearMap.ker (frameExteriorD B 0)).subtype
  refine LinearEquiv.ofBijective W.subtype ⟨Subtype.coe_injective,?_⟩
  intro x
  refine ⟨⟨x,logarithmic_function p normal b r u hr hdt hc ids hn hp x.1 ?_⟩,rfl⟩
  have hx : frameExteriorD B 0 x.1 = 0 := x.2
  rw [hx]
  exact Submodule.zero_mem _

end Chosen

section Canonical
variable {K A S J : Type*} [Field K] [CharZero K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (normal : J ↪ Fin d) (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J → A)
variable (hdt : ∀ i, b (normal i) = D K A (r i))
variable (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
variable (ids : List J) (hn : ids.Nodup) (all : ∀ i, i∈ids)
variable [IsLocalization.Away (ids.map r).prod S]
local notation "P" => List.prod (List.map r ids)
local notation "U" => componentUnit (S:=S) r ids all
local notation "C" => logBasis P normal b U

private theorem product_eq_map_prod (v : J → Sˣ) (xs : List J) :
    PoleOrder.productEquation v xs = (xs.map v).prod := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [PoleOrder.productEquation,List.map_cons,List.prod_cons,ih]

private theorem canonical_product : algebraMap A S P = (PoleOrder.productEquation U ids:S) := by
  rw [product_eq_map_prod]
  exact (product_units_val r ids (componentUnit_val (S:=S) r ids all)).symm

include hdt hc hn
/-- For the actual localization at the product of all the ambient
divisor parameters, logarithmic comparison in positive degrees
requires only an ordinary closed coframe containing their differentials. -/
def canonicalComparison (n : ℕ) :
    subcomplexCohom (frameExteriorD C n) (frameExteriorD C (n+1))
      (weightSpace (A:=A) U n d) (weightSpace (A:=A) U (n+1) d) ≃ₗ[K]
      FaceStratumCech.LinearCohom (frameExteriorD C n) (frameExteriorD C (n+1)) :=
  comparison P normal b r U (fun i => (componentUnit_val (S:=S) r ids all i).symm) hdt hc ids hn
    (canonical_product r ids all) n

/-- On cocycles this equivalence takes the class of a logarithmic form
to its class in the de Rham complex of the complement. -/
theorem canonicalComparison_mk (n : ℕ)
    (x : (weightSpace (A:=A) U (n+1) d).comap (LinearMap.ker (frameExteriorD C (n+1))).subtype) :
    canonicalComparison normal b r hdt hc ids hn all n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x.1 := rfl

/-- The same canonical comparison in degree zero. -/
def canonicalComparisonZero :
    (weightSpace (A:=A) U 0 d).comap (LinearMap.ker (frameExteriorD C 0)).subtype ≃ₗ[K]
      LinearMap.ker (frameExteriorD C 0) :=
  comparisonZero P normal b r U (fun i => (componentUnit_val (S:=S) r ids all i).symm) hdt hc ids hn
    (canonical_product r ids all)

end Canonical

end
end BinomialPowerSums.CartierCrossing
