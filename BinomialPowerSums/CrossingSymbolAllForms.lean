import BinomialPowerSums.CrossingSymbolOnFace

/-! # The geometric Poincaré residue on arbitrary regular forms

Wedging any regular form with the ordered logarithmic differentials
of a face and applying the residue gives its ordinary restriction to
that face. All other components are zero. -/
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

/-- The defining normalization of the residue on a chart, for every
regular ambient Kähler form. The target is the genuine restriction of
that form to the scheme-theoretic intersection. -/
theorem gradedFaceForms_regular (hinj : Function.Injective (algebraMap A S)) {w q:ℕ}
    (ht : ∀ l : Fin (w+1+q) ↪o Fin d,transverse (fun j => t (l j)) Finset.univ (w+1))
    (σ : Fin (w+1)→J) (H : Fin (w+1) ↪o Fin d) (hσ : ∀ i,normal (σ i)=H i)
    (G : ActiveFace (components normal) (w+1)) (hG : G.1.1=(Set.powersetCard.ofFinEmbEquiv H).1)
    (η : ⋀[A]^q Ω[A⁄K]) :
    gradedFaceForms p normal b r u hr hdt hinj w q ht (ResidueSymbol.gradedSymbol u σ q η) =
      Pi.single G (exteriorPullback K A (FaceRing t G.1.1) q η) := by
  let Q (T : ActiveFace (components normal) (w+1)) := ⋀[FaceRing t T.1.1]^q Ω[FaceRing t T.1.1⁄K]
  let f := (gradedFaceForms p normal b r u hr hdt hinj w q ht).toLinearMap.comp (ResidueSymbol.gradedSymbol u σ q)
  let z := (LinearMap.single A Q G).comp (exteriorPullback K A (FaceRing t G.1.1) q)
  suffices he : f=z from LinearMap.congr_fun he η
  let C := (b.exteriorPower q).reindex Set.powersetCard.ofFinEmbEquiv.symm
  apply C.ext
  intro l
  have hC : C l=exteriorPower.ιMulti A q (fun i => b (l i)) := by
    simp only [C,Module.Basis.reindex_apply,Equiv.symm_symm,exteriorPower.basis_apply,
      exteriorPower.ιMulti_family,Equiv.symm_apply_apply,Function.comp_def]
  rw [hC]
  by_cases h : ∃j,l j∈G.1.1
  · obtain ⟨j,hj⟩ := h
    obtain ⟨i,hi⟩ := (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range H _).1 (hG ▸ hj)
    have hji : b (l j) = D K A (r (σ i)) := by rw [← hi,← hσ,hdt]
    have hs : ResidueSymbol.formSymbol u σ q (exteriorPower.ιMulti A q (fun i => b (l i)))=0 := by
      rw [ResidueSymbol.formSymbol_wedge]
      exact ResidueSymbol.conormal r u hr σ _ i j hji
    have h0 : ResidueSymbol.gradedSymbol u σ q (exteriorPower.ιMulti A q (fun i => b (l i)))=0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change ResidueSymbol.formSymbol u σ q _∈_
      rw [hs]
      exact Submodule.zero_mem _
    have hr0 : algebraMap A (FaceRing t G.1.1) (r (σ i))=0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.subset_span
      refine ⟨normal (σ i),?_,chartFactor_normal normal r (σ i)⟩
      rwa [hσ,hi]
    have he : exteriorPullback K A (FaceRing t G.1.1) q (exteriorPower.ιMulti A q (fun i => b (l i)))=0 := by
      rw [exteriorPullback_wedge]
      apply (exteriorPower.ιMulti (FaceRing t G.1.1) q).map_coord_zero j
      rw [hji,KaehlerDifferential.map_D,hr0,map_zero]
    change gradedFaceForms p normal b r u hr hdt hinj w q ht _=Pi.single G _
    rw [h0,map_zero,he,Pi.single_zero]
  · let v : Fin q ↪o Survivor G.1.1 := OrderEmbedding.ofStrictMono (fun i => ⟨l i,fun h' => h ⟨i,h'⟩⟩) l.strictMono
    let hb := fun i (hi:i∈G.1.1) => factor_normal normal b r hdt i (G.2 hi)
    have he : faceExteriorCoframe t G.1.1 b hb q v =
        exteriorPullback K A (FaceRing t G.1.1) q (exteriorPower.ιMulti A q (fun i => b (l i))) := by
      rw [exteriorPullback_wedge]
      simp only [faceExteriorCoframe,Module.Basis.reindex_apply,Equiv.symm_symm,exteriorPower.basis_apply,
        exteriorPower.ιMulti_family,Equiv.symm_apply_apply,Function.comp_def,faceCoframe_apply]
      rfl
    exact (gradedFaceForms_on_face p normal b r u hr hdt hinj ht σ H hσ ⟨G.1,v⟩ G.2 hG).trans
      (congrArg (Pi.single G) he)

end
end BinomialPowerSums.CartierCrossing
