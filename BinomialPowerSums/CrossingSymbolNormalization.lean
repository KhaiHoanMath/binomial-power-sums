import BinomialPowerSums.CrossingSymbolCoordinates
import BinomialPowerSums.CrossingSymbolMapNaturality

/-! # Normalization of Poincaré residue on genuine face basis forms

The inverse residue sends a basis wedge supported on one intersection
to the class of the corresponding dlog symbol. Every other intersection
has zero component. Both sides are actual exterior Kähler modules. -/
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

/-- The signed residue of the normalized basis symbol is a single
ordinary Kähler basis wedge on its chosen intersection. -/
theorem gradedFaceForms_symbol (hinj : Function.Injective (algebraMap A S)) {w q:ℕ}
    (ht : ∀ l : Fin (w+1+q) ↪o Fin d,transverse (fun j => t (l j)) Finset.univ (w+1))
    (σ : Fin (w+1)→J) (s : Fin (w+1+q) ↪o Fin d) (T : SlotFamily (w+1+q) (w+1))
    (hσ : ∀i,normal (σ i)=s (normalFirst T.1 T.2.2 (Fin.castAdd q i)))
    (hN : T.1.map s.toEmbedding ⊆ components normal) :
    let G : ActiveFace (components normal) (w+1) := ⟨⟨T.1.map s.toEmbedding,(Finset.card_map _).trans T.2.2⟩,hN⟩
    let l := survivorWedge s T.1 T.2.2
    let θ := fun j => b (l j).1
    gradedFaceForms p normal b r u hr hdt hinj w q ht (ResidueSymbol.gradedSymbol u σ q (exteriorPower.ιMulti A q θ)) =
      Pi.single G ((faceExteriorCoframe t G.1.1 b (fun i hi => factor_normal normal b r hdt i (G.2 hi)) q) l) := by
  let G : ActiveFace (components normal) (w+1) := ⟨⟨T.1.map s.toEmbedding,(Finset.card_map _).trans T.2.2⟩,hN⟩
  let v := survivorWedge s T.1 T.2.2
  let θ := fun j => b (v j).1
  let x : weight (K:=K) (A:=A) u (w+1+q) (w+1) :=
    ⟨orderedBasisSymbol b u σ s T,orderedBasisSymbol_mem p normal b r u hr hdt σ s T hσ⟩
  have hx : ResidueSymbol.gradedSymbol u σ q (exteriorPower.ιMulti A q θ)=Submodule.Quotient.mk x := by
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact ResidueSymbol.formSymbol_wedge u σ θ
  let g₀ : FaceWedge d (w+1) q := ⟨G.1,v⟩
  let m₀ : MarkedWedge d (w+1) q := ⟨s,⟨T.1,T.2.2⟩⟩
  let E (C : ActiveFace (components normal) (w+1)) := faceExteriorCoframe t C.1.1 b
    (fun i hi => factor_normal normal b r hdt i (C.2 hi)) q
  change gradedFaceForms p normal b r u hr hdt hinj w q ht (ResidueSymbol.gradedSymbol u σ q (exteriorPower.ιMulti A q θ)) =
    Pi.single G (E G v)
  rw [hx]
  funext C
  apply (E C).equivFun.injective
  funext l
  let g : FaceWedge d (w+1) q := ⟨C.1,l⟩
  obtain ⟨m,hm⟩ := (markedWedgeEquiv d (w+1) q).surjective (faceWedgeEquiv d (w+1) q g)
  have hδ : (E C).equivFun (gradedFaceForms p normal b r u hr hdt hinj w q ht (Submodule.Quotient.mk x) C) l =
      if m=m₀ then 1 else 0 := gradedFaceForms_symbol_coordinate p normal b r u hr hdt σ s T hσ hinj ht m g C.2 hm
  rw [hδ]
  have hmiff : m=m₀ ↔ g=g₀ := by
    rw [← (markedWedgeEquiv d (w+1) q).injective.eq_iff,hm,show markedWedgeEquiv d (w+1) q m₀=
      faceWedgeEquiv d (w+1) q g₀ from marked_as_face s T.1 T.2.2]
    exact (faceWedgeEquiv d (w+1) q).injective.eq_iff
  by_cases hc : C=G
  · subst C
    rw [Pi.single_eq_same,Module.Basis.equivFun_self]
    by_cases hl : l=v
    · subst l
      simp [hmiff,g,g₀]
    · have hne : g≠g₀ := fun he => hl (eq_of_heq (Sigma.mk.inj he).2)
      simp [hmiff,hne,Ne.symm hl]
  · have hne : g≠g₀ := fun he => hc (Subtype.ext (congrArg Sigma.fst he))
    simp [hmiff,hne,Pi.single_eq_of_ne hc]

end
end BinomialPowerSums.CartierCrossing
