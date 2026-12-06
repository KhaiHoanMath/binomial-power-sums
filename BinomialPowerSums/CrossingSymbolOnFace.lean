import BinomialPowerSums.CrossingSymbolNormalization
import BinomialPowerSums.CrossingSortedNormals

/-! # Residue of a chosen face and its surviving tangent wedge -/
namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CrossingResidue
open scoped Classical ExteriorAlgebra
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A) (u : J→Sˣ)
variable (hr : ∀ i,algebraMap A S (r i)=(u i:S)) (hdt : ∀j,b (normal j)=D K A (r j))
local notation "t" => chartFactor normal r

/-- Conversely, starting with any selected face and its genuine surviving
basis wedge, the dlog symbol of its ordered components is the normalized
inverse image of that wedge under the geometric residue isomorphism. -/
theorem gradedFaceForms_on_face (hinj : Function.Injective (algebraMap A S)) {w q:ℕ}
    (ht : ∀ l : Fin (w+1+q) ↪o Fin d,transverse (fun j => t (l j)) Finset.univ (w+1))
    (σ : Fin (w+1)→J) (H : Fin (w+1) ↪o Fin d) (hσ : ∀ i,normal (σ i)=H i)
    (g : FaceWedge d (w+1) q) (hg : g.1.1 ⊆ components normal)
    (hG : g.1.1=(Set.powersetCard.ofFinEmbEquiv H).1) :
    let G : ActiveFace (components normal) (w+1) := ⟨g.1,hg⟩
    let θ := fun j => b (g.2 j).1
    gradedFaceForms p normal b r u hr hdt hinj w q ht (ResidueSymbol.gradedSymbol u σ q (exteriorPower.ιMulti A q θ)) =
      Pi.single G ((faceExteriorCoframe t G.1.1 b (fun i hi => factor_normal normal b r hdt i (G.2 hi)) q) g.2) := by
  obtain ⟨⟨s,⟨U,hU⟩⟩,he⟩ := (markedWedgeEquiv d (w+1) q).surjective (faceWedgeEquiv d (w+1) q g)
  have hg' := (faceWedgeEquiv d (w+1) q).injective (he.symm.trans (marked_as_face s U hU))
  subst g
  have hH : normalWedge s U hU=H := normalWedge_eq s U hU H hG
  have hs (i : Fin (w+1)) : normal (σ i)=s (normalFirst U hU (Fin.castAdd q i)) :=
    (hσ i).trans (congrArg (fun f : Fin (w+1) ↪o Fin d => f i) hH.symm)
  exact gradedFaceForms_symbol p normal b r u hr hdt hinj ht σ s ⟨U,Finset.subset_univ _,hU⟩ hs hg

end
end BinomialPowerSums.CartierCrossing
