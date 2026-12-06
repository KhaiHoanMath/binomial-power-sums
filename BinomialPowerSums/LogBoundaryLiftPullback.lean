import BinomialPowerSums.LogBoundaryGradedHomotopy
import BinomialPowerSums.LogBoundaryPullback

/-! # Restricting the parameter connection on logarithmic charts

Compatible lifts commute strictly with restriction, independently of the
two frames. If the lift on an overlap differs by a relative tangent field,
the discrepancy on a residue-graded cocycle is a filtered coboundary. -/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
variable {K R S T : Type*} [Field K] [CommRing R] [CommRing S] [CommRing T]
  [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower K S T] [Algebra R S] [Algebra R T]
variable {d e : ℕ} {b : Module.Basis (Fin d) S Ω[S⁄K]} {c : Module.Basis (Fin e) T Ω[T⁄K]}

private theorem exactWedge_pullback {k : ℕ} (f : Fin k → S) :
    exteriorPullback K S T k (exactWedge f) = exactWedge (fun i => algebraMap S T (f i)) := by
  rw [exactWedge,exteriorPullback_wedge]
  simp_rw [map_D]
  rfl

/-- Canonical pullback commutes with the Lie action of compatible scalar
lifts. Each chart may have its own commuting cotangent frame. -/
theorem liftAction_pullback (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (hc : ∀ i j, Function.Commute (frameDerivative c i) (frameDerivative c j))
    {P : Derivation R S S} {Q : Derivation R T T} (L : LiftAction b P) (M : LiftAction c Q)
    (h : ∀ a : S, algebraMap S T (P a) = Q (algebraMap S T a))
    (k : ℕ) (x : form (K:=K) (S:=S) k) :
    exteriorPullback K S T k (L.act k x) = M.act k (exteriorPullback K S T k x) := by
  have extend (n : ℕ) (hW : ∀ f : Fin n → S, exteriorPullback K S T n (L.act n (exactWedge f)) =
      M.act n (exteriorPullback K S T n (exactWedge f))) (z : form (K:=K) (S:=S) n) :
      exteriorPullback K S T n (L.act n z) = M.act n (exteriorPullback K S T n z) := by
    let F := (exteriorPullback K S T n).toAddMonoidHom.comp (L.act n)
    let G := (M.act n).comp (exteriorPullback K S T n).toAddMonoidHom
    have he : F=G := by
      apply ext_on_exact_generators
      intro a f
      change exteriorPullback K S T n (L.act n (a • exactWedge f)) =
        M.act n (exteriorPullback K S T n (a • exactWedge f))
      rw [L.leibniz,map_add,map_smul,map_smul,map_smul,hW,← IsScalarTower.algebraMap_smul T (P a),
        ← IsScalarTower.algebraMap_smul T a,← IsScalarTower.algebraMap_smul T a,M.leibniz,h]
    exact DFunLike.congr_fun he z
  induction k with
  | zero =>
    apply extend
    intro f
    rw [L.empty,map_zero,exactWedge_pullback,M.empty]
  | succ k ih =>
    apply extend
    intro f
    rw [exactWedge_succ b hb f,L.closed,exteriorPullback_d K S T b c hb hc,ih,
      exteriorPullback_d K S T b c hb hc,M.closed]

variable {A B I : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra A S] [Algebra A T]
  [Algebra B T] [IsScalarTower A B T] [IsScalarTower A S T]
  [Algebra K A] [Algebra K B] [IsScalarTower K A S] [IsScalarTower K B T]

/-- On a restriction square, locally chosen lifts induce the same action
on the class of a cocycle modulo lower pole weights after a tangent change.
The cochain mediating the comparison retains the original pole bound. -/
theorem liftAction_overlap_mod_lower
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (hc : ∀ i j, Function.Commute (frameDerivative c i) (frameDerivative c j))
    {P : Derivation R S S} {Q U : Derivation R T T} (L : LiftAction b P) (M : LiftAction c Q)
    (N : LiftAction c U) (h : ∀ a : S, algebraMap S T (P a) = Q (algebraMap S T a))
    (h' : ∀ z : K, U (algebraMap K T z) = Q (algebraMap K T z))
    (v : I → Sˣ) (u : I → Bˣ)
    (hv : TangentToBoundary (A:=B) (verticalDifference U Q h')
      (fun i => Units.map (algebraMap B T).toMonoidHom (u i) * Units.map (algebraMap S T).toMonoidHom (v i)))
    (n w : ℕ) (x : form (K:=K) (S:=S) (n+1)) (hx : x ∈ weight (A:=A) v (n+1) (w+1))
    (hx' : frameExteriorD b (n+1) x ∈ weight (A:=A) v (n+2) w) :
    let v' := fun i => Units.map (algebraMap B T).toMonoidHom (u i) * Units.map (algebraMap S T).toMonoidHom (v i)
    ∃ y ∈ weight (A:=B) v' n (w+1),
      N.act (n+1) (exteriorPullback K S T (n+1) x) - exteriorPullback K S T (n+1) (L.act (n+1) x) -
        frameExteriorD c n y ∈ weight (A:=B) v' (n+1) w := by
  dsimp only
  rw [liftAction_pullback hb hc L M h]
  apply lifts_agree_mod_lower hc N M h' _ hv
  · exact exteriorPullback_weight_unit_change v u _ _ hx
  · rw [← exteriorPullback_d K S T b c hb hc]
    exact exteriorPullback_weight_unit_change v u _ _ hx'

end
end BinomialPowerSums.LogBoundary
