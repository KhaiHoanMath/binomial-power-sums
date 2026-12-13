import BinomialPowerSums.CartierCrossingEtaleResidue
import BinomialPowerSums.CrossingResidueTangential
import BinomialPowerSums.UniversalLogGradeDifferential

/-! # Poincaré residue as an isomorphism with the shifted differential

On each adapted crossing chart the universal exterior derivative on the
positive pole-weight quotient is identified by residue with the ordinary
de Rham differential of the intersections, multiplied by the shift sign.
No choice of a splitting of the chart as a product is needed. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary CrossingResidue
open scoped ExteriorAlgebra Classical
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}

section Crossing
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J → A) (u : J → Sˣ)
variable (hr : ∀ i, algebraMap A S (r i) = (u i:S)) (hdt : ∀ i, b (normal i) = D K A (r i))
variable (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
variable (hinj : Function.Injective (algebraMap A S))
local notation "B" => logBasis p normal b u
local notation "t" => chartFactor normal r
local notation "N" => components normal

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
include hr hdt hc in
private theorem exteriorResidue_d
    (hl : ∀ i x, x∈logOne (A:=A) u → ∃ a:A, algebraMap A S a=(B).coord i x)
    (hreg : ∀ i x, x∈regularOne (A:=A) → ∃ a:A, algebraMap A S (t i*a)=(B).coord i x)
    (hB : ∀ i, B i∈logOne (A:=A) u)
    (hR : ∀ i, algebraMap A S (t i) • B i∈regularOne (A:=A))
    (hoff : ∀ i∉N, t i=1) (hon : ∀ i∈N, b i=D K A (t i))
    (w q : ℕ)
    (ht : ∀ s : Fin (w+1+q) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (ht' : ∀ s : Fin (w+1+(q+1)) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (x : ExteriorGrade (K:=K) A u (w+1+q) w) (T : ActiveFace N (w+1)) :
    groupFaceForms t N b hoff hon (w+1) (q+1)
      (exteriorResidueEquiv B u t hl hreg hB hR hinj (w+1+(q+1)) w ht'
        (universalGradeD (A:=A) (K:=K) u (w+1+q) w x)) T =
      (-1:ℤ)^(w+1) • deRhamDifferential (A:=K) q
        (groupFaceForms t N b hoff hon (w+1) q
          (exteriorResidueEquiv B u t hl hreg hB hR hinj (w+1+q) w ht x) T) := by
  obtain ⟨y,c,rfl,hy⟩ := exteriorGrade_representative B u t hl hreg hB hR hinj (w+1+q) w ht x
  let z : weight (K:=K) (A:=A) u (w+1+(q+1)) (w+1) :=
    ⟨deRhamDifferential (A:=K) (w+1+q) y.1,universalD_weight u _ _ y.2⟩
  have hz (s : Fin (w+1+(q+1)) ↪o Fin d) :
      formCoordinates B (w+1+(q+1)) z.1 s =
      algebraMap A S (insertSum (fun j => t (s j)) Finset.univ (w+1) (residueCoefficientD b c s)) := by
    have e := formCoordinates_exteriorD_residue p normal b r u hr hdt c y.1 hy s
    rw [UniversalExterior.frameExteriorD_eq_universal B (logBasis_closed p normal b r u hr hdt hc)] at e
    exact e
  change groupFaceForms t N b hoff hon (w+1) (q+1)
    (exteriorResidueEquiv B u t hl hreg hB hR hinj _ w ht' (Submodule.Quotient.mk z)) T = _
  rw [exteriorResidueEquiv_class B u t hl hreg hB hR hinj _ w ht' z _ hz,
    exteriorResidueEquiv_class B u t hl hreg hB hR hinj _ w ht y c hy]
  exact groupFaceForms_d t N b hoff hon hc c T

include hc in
/-- In all positive weights, the residue on a crossing identifies the
graded differential with the face differential, signed by the weight. -/
theorem gradedFaceForms_d (w q : ℕ)
    (ht : ∀ s : Fin (w+1+q) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (ht' : ∀ s : Fin (w+1+(q+1)) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (x : ExteriorGrade (K:=K) A u (w+1+q) w) (T : ActiveFace N (w+1)) :
    gradedFaceForms p normal b r u hr hdt hinj w (q+1) ht'
      (universalGradeD (A:=A) (K:=K) u (w+1+q) w x) T =
      (-1:ℤ)^(w+1) • deRhamDifferential (A:=K) q
        (gradedFaceForms p normal b r u hr hdt hinj w q ht x T) := by
  unfold gradedFaceForms residueCoordinates
  simp only [LinearEquiv.trans_apply]
  exact exteriorResidue_d p normal b r u hr hdt hc hinj _ _ _ _ _ _ w q ht ht' x T

end Crossing

section Etale
variable [Fintype J] [Algebra (MvPolynomial (Fin d) K) A] [Module.Flat (MvPolynomial (Fin d) K) A]
variable (normal : J ↪ Fin d) [IsLocalization.Away (∏j,flatEquation (K:=K) (A:=A) normal j) S]
local notation "u" => flatUnit (K:=K) (A:=A) (S:=S) normal

/-- Differential compatibility on a flat coordinate chart, with no
additional transversality hypotheses on the intersections. -/
theorem flatGradedFaceForms_d (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ j,b (normal j) = D K A (flatEquation (K:=K) normal j))
    (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (w q : ℕ) (x : ExteriorGrade (K:=K) A u (w+1+q) w) (T : ActiveFace (components normal) (w+1)) :
    flatGradedFaceForms normal b hb w (q+1) (universalGradeD (A:=A) (K:=K) u (w+1+q) w x) T =
      (-1:ℤ)^(w+1) • deRhamDifferential (A:=K) q (flatGradedFaceForms normal b hb w q x T) :=
  gradedFaceForms_d _ normal b _ u _ hb hc _ w q _ _ x T

end Etale

end
end BinomialPowerSums.CartierCrossing
