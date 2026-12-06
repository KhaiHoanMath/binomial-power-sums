import BinomialPowerSums.CartierCrossingResidue
import BinomialPowerSums.CrossingResidueReindex

/-! # Exterior forms on all strata of a crossing

The true pole-weight quotient in degree p+q is the product of the
ordinary q-form modules of the p-fold scheme-theoretic intersections.
All maps here are linear over the ambient affine coordinate ring. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary CrossingResidue
open scoped ExteriorAlgebra Classical
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}

/-- The ambient coframe positions occupied by boundary equations. -/
def components (normal : J ↪ Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun i => ∃ j, normal j=i

/-- The actual positive pole-weight quotient, expressed as genuine
Kähler forms on the intersections cut out by the selected equations.
The ordering on the ambient coframe fixes the coefficient conventions. -/
def gradedFaceForms (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J → A) (u : J → Sˣ)
    (hr : ∀ i, algebraMap A S (r i) = (u i:S)) (hdt : ∀ i, b (normal i) = D K A (r i))
    (hinj : Function.Injective (algebraMap A S)) (w q : ℕ)
    (ht : ∀ s : Fin (w+1+q) ↪o Fin d, transverse (fun j => chartFactor normal r (s j)) Finset.univ (w+1)) :
    ExteriorGrade (K:=K) A u (w+1+q) w ≃ₗ[A]
      ((T : ActiveFace (components normal) (w+1)) →
        ⋀[FaceRing (chartFactor normal r) T.1.1]^q Ω[FaceRing (chartFactor normal r) T.1.1⁄K]) := by
  have htangent (i : Fin d) (hi : i∉components normal) : chartFactor normal r i=1 := by
    apply chartFactor_other
    simpa [components] using hi
  have hnormal (i : Fin d) (hi : i∈components normal) : b i=D K A (chartFactor normal r i) := by
    obtain ⟨j,rfl⟩ : ∃j,normal j=i := (Finset.mem_filter.mp hi).2
    rw [chartFactor_normal,hdt]
  exact (residueCoordinates p normal b r u hr hdt hinj (w+1+q) w ht).trans
    (groupFaceForms (chartFactor normal r) (components normal) b htangent hnormal (w+1) q)

end
end BinomialPowerSums.CartierCrossing
