import BinomialPowerSums.LogBoundaryLiftActions
import BinomialPowerSums.LogBoundaryGraded

/-! # Independence of the parameter lift on residue-graded cohomology

Contraction descends to the weight quotients. Its graded commutator with
the exterior differential is the operator induced by the vertical difference.
In particular a cocycle modulo lower weights has the same cohomology class
under any two tangent lifts, even when the representative is not closed. -/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
variable {K A S I : Type*} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra A S] [Algebra K S] [IsScalarTower K A S]
variable {d : ℕ}

private def gradedMk {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P Q : Submodule F V) : P →ₗ[F] gradedQuotient P Q := (Q.comap P.subtype).mkQ

private def gradedMap {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (P Q : Submodule F V) (P' Q' : Submodule F W) (f : V →ₗ[F] W)
    (hp : ∀ x ∈ P, f x ∈ P') (hq : ∀ x ∈ Q, f x ∈ Q') : gradedQuotient P Q →ₗ[F] gradedQuotient P' Q' :=
  (Q.comap P.subtype).mapQ (Q'.comap P'.subtype) ((f.comp P.subtype).codRestrict P' (fun x => hp _ x.2))
    (fun x hx => hq x.1 hx)

/-- The quotient map from a form of weight at most w+1 to its class mod W_w. -/
def weightClass (u : I → Sˣ) (n w : ℕ) :
    weightSpace (K:=K) (A:=A) u n (w+1) →ₗ[K] weightGraded (K:=K) (A:=A) u n w :=
  gradedMk _ _

private def weightMap {u : I → Sˣ} {n m : ℕ} (w : ℕ) (F : form (K:=K) (S:=S) n →ₗ[K] form (K:=K) (S:=S) m)
    (hF : ∀ j x, x ∈ weight (A:=A) u n j → F x ∈ weight (A:=A) u m j) :
    weightGraded (K:=K) (A:=A) u n w →ₗ[K] weightGraded (K:=K) (A:=A) u m w :=
  gradedMap _ _ _ _ F (hF (w+1)) (hF w)

/-- A tangent field induces a degree-minus-one operator on each quotient. -/
def weightGradedContraction (V : Derivation K S S) (u : I → Sˣ)
    (hv : TangentToBoundary (A:=A) V u) (n w : ℕ) :
    weightGraded (K:=K) (A:=A) u (n+1) w →ₗ[K] weightGraded (K:=K) (A:=A) u n w :=
  weightMap w ((contraction V n).restrictScalars K) (fun j _ => contraction_weight V u hv n j)

/-- The action induced on logarithmic weights by a vertical tangent field. -/
def weightGradedCartan (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u : I → Sˣ)
    (hv : TangentToBoundary (A:=A) V u) (n w : ℕ) :
    weightGraded (K:=K) (A:=A) u (n+1) w →ₗ[K] weightGraded (K:=K) (A:=A) u (n+1) w :=
  weightMap w (cartanOperator b V n) (fun j _ => cartan_weight b hb V u hv n j)

/-- The homotopy identity holds on the quotient itself. -/
theorem weightGraded_homotopy (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u : I → Sˣ) (hv : TangentToBoundary (A:=A) V u)
    (n w : ℕ) (x : weightGraded (K:=K) (A:=A) u (n+1) w) :
    weightGradedCartan b hb V u hv n w x =
      weightGradedD b hb u n w (weightGradedContraction V u hv n w x) +
      weightGradedContraction V u hv (n+1) w (weightGradedD b hb u (n+1) w x) := by
  obtain ⟨y⟩ := x
  change weightClass u (n+1) w _ = weightClass u (n+1) w _ + weightClass u (n+1) w _
  rw [← map_add]
  apply congrArg (weightClass (A:=A) (K:=K) u (n+1) w)
  rfl

/-- Cartan acts trivially on the cohomology of each residue-graded term. -/
theorem weightGradedCartan_boundary (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u : I → Sˣ) (hv : TangentToBoundary (A:=A) V u)
    (n w : ℕ) (x : weightGraded (K:=K) (A:=A) u (n+1) w)
    (hx : weightGradedD b hb u (n+1) w x = 0) :
    weightGradedCartan b hb V u hv n w x ∈ LinearMap.range (weightGradedD b hb u n w) := by
  refine ⟨weightGradedContraction V u hv n w x,?_⟩
  rw [weightGraded_homotopy b hb V u hv n w, hx, map_zero, add_zero]

/-- On representatives of graded cocycles the difference of the two Lie
actions has a primitive modulo lower weight. Here d x may be nonzero. -/
theorem lifts_agree_mod_lower {R : Type*} [CommRing R] [Algebra R S]
    {b : Module.Basis (Fin d) S Ω[S⁄K]}
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    {P Q : Derivation R S S} (L : LiftAction b P) (M : LiftAction b Q)
    (h : ∀ z : K, P (algebraMap K S z) = Q (algebraMap K S z)) (u : I → Sˣ)
    (hv : TangentToBoundary (A:=A) (verticalDifference P Q h) u) (n w : ℕ)
    (x : form (K:=K) (S:=S) (n+1)) (hx : x ∈ weight (A:=A) u (n+1) (w+1))
    (hc : frameExteriorD b (n+1) x ∈ weight (A:=A) u (n+2) w) :
    ∃ y ∈ weight (A:=A) u n (w+1),
      L.act (n+1) x - M.act (n+1) x - frameExteriorD b n y ∈ weight (A:=A) u (n+1) w := by
  rw [lift_difference hb L M h]
  let V := verticalDifference P Q h
  refine ⟨contraction V n x, contraction_weight V u hv _ _ hx, ?_⟩
  change frameExteriorD b n (contraction V n x) + contraction V (n+1) (frameExteriorD b (n+1) x) -
    frameExteriorD b n (contraction V n x) ∈ _
  rw [add_sub_cancel_left]
  exact contraction_weight V u hv _ _ hc

end
end BinomialPowerSums.LogBoundary
