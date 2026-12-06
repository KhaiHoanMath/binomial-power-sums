import BinomialPowerSums.CartierCrossingFaceForms
import BinomialPowerSums.CrossingResidueOrderedFace
import BinomialPowerSums.CrossingResidueIncidence

/-! # The signed Poincaré residue of a lifted chart form -/
namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CrossingResidue
open scoped ExteriorAlgebra Classical
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (normal : J ↪ Fin d) (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A)

theorem factor_tangent (i : Fin d) (hi : i∉components normal) : chartFactor normal r i=1 := by
  apply chartFactor_other
  simpa [components] using hi

theorem factor_normal (hdt : ∀j,b (normal j)=D K A (r j)) (i : Fin d) (hi : i∈components normal) :
    b i=D K A (chartFactor normal r i) := by
  obtain ⟨j,rfl⟩ : ∃j,normal j=i := (Finset.mem_filter.mp hi).2
  rw [chartFactor_normal,hdt]

variable (p : A) [IsLocalization.Away p S] (u : J→Sˣ)
variable (hr : ∀ i,algebraMap A S (r i)=(u i:S)) (hdt : ∀j,b (normal j)=D K A (r j))
local notation "B" => logBasis p normal b u
local notation "t" => chartFactor normal r

/-- The geometric chart comparison on any lifted form, in the actual
surviving directions of the chosen face. -/
theorem gradedFaceForms_class (hinj : Function.Injective (algebraMap A S)) {w q:ℕ}
    (ht : ∀ s : Fin (w+1+q) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (x : weight (K:=K) (A:=A) u (w+1+q) (w+1))
    (c : (s : Fin (w+1+q) ↪o Fin d) → SlotFamily (w+1+q) (w+1) → A)
    (hc : ∀s,formCoordinates B (w+1+q) x.1 s=algebraMap A S (insertSum (fun j => t (s j)) Finset.univ (w+1) (c s)))
    (m : MarkedWedge d (w+1) q) (g : FaceWedge d (w+1) q) (hg : g.1.1⊆components normal)
    (hp : markedWedgeEquiv d (w+1) q m=faceWedgeEquiv d (w+1) q g) :
    (faceExteriorCoframe t g.1.1 b (fun i hi => factor_normal normal b r hdt i (hg hi)) q).equivFun
      (gradedFaceForms p normal b r u hr hdt hinj w q ht (Submodule.Quotient.mk x) ⟨g.1,hg⟩) g.2 =
      Equiv.Perm.sign (normalFirst m.2.1 m.2.2) • Ideal.Quotient.mk (faceIdeal t g.1.1)
        (c m.1 ⟨m.2.1,Finset.subset_univ _,m.2.2⟩) := by
  let H := groupFaceForms t (components normal) b (factor_tangent normal r) (factor_normal normal b r hdt) (w+1) q
  let C := (faceExteriorCoframe t g.1.1 b (fun i hi => factor_normal normal b r hdt i (hg hi)) q).equivFun
  have he := residueCoordinates_class p normal b r u hr hdt hinj (w+1+q) w ht x c hc
  exact (congrArg (fun z => C (H z ⟨g.1,hg⟩) g.2) he).trans
    (groupFaceForms_class t (components normal) b (factor_tangent normal r) (factor_normal normal b r hdt) _ _ c m g hg hp)

end
end BinomialPowerSums.CartierCrossing
