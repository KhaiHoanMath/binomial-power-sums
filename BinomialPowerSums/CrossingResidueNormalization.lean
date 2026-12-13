import BinomialPowerSums.CrossingResidueBasisCoordinates
import BinomialPowerSums.CrossingResidueVanishing
import BinomialPowerSums.CrossingResidueExtension

/-! # Poincaré normalization in all positive weights

A normal-first wedge has just one possible residue face. Its component on
that face is restriction of the ordinary form. This characterization
works for arbitrary regular forms, including functions in degree zero. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary CartierCrossing
open scoped ExteriorAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 700000
universe u
variable {K A S J : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d w q : ℕ}
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (B : Module.Basis (Fin d) S Ω[S⁄K])
    (u : J → Sˣ) (t : Fin d → A) (N : Finset (Fin d))
    (hB : ∀ i,map K K A S (b i)=algebraMap A S (t i) • B i)
    (hoff : ∀ i∉N, t i=1) (hon : ∀ i∈N, b i=D K A (t i))
    (hl : ∀ i x, x∈logOne (A:=A) u → ∃ a:A, algebraMap A S a=B.coord i x)
    (hreg : ∀ i x, x∈regularOne (A:=A) → ∃ a:A, algebraMap A S (t i*a)=B.coord i x)
    (hlog : ∀ i, B i∈logOne (A:=A) u)
    (hR : ∀ i, algebraMap A S (t i) • B i∈regularOne (A:=A))
    (hinj : Function.Injective (algebraMap A S))
    (ht : ∀ s : Fin (w+1+q) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (T : ActiveFace N (w+1))
    (ha : ∀ i, normalBlock B T.1 i ∈ logOne (A:=A) u)

local notation "E" => LinearEquiv.trans (exteriorResidueEquiv B u t hl hreg hlog hR hinj (w+1+q) w ht)
  (groupFaceForms t N b hoff hon (w+1) q)

include hB in
private theorem extension_tangent (s : Fin q ↪o Survivor T.1.1) :
    E (normalClass u (normalBlock B T.1) ha q (tangentWedge b ⟨T.1,s⟩)) =
      Pi.single T (exteriorPullback K A (FaceRing t T.1.1) q (tangentWedge b ⟨T.1,s⟩)) := by
  let m := (normalFace d (w+1) q).symm ⟨T.1,s⟩
  let x : weight (K:=K) (A:=A) u (w+1+q) (w+1) :=
    ⟨normalWedge (normalBlock B T.1) q (tangentWedge b ⟨T.1,s⟩),normalWedge_mem u _ ha _⟩
  have hx (j : Fin (w+1+q) ↪o Fin d) :
      formCoordinates B (w+1+q) x.1 j =
        algebraMap A S (insertSum (fun i => t (j i)) Finset.univ (w+1) (singleLift A m j)) := by
    have h := normalWedge_coordinates b B t hB m j
    rw [show normalFace d (w+1) q m = ⟨T.1,s⟩ from (normalFace d (w+1) q).apply_symm_apply _] at h
    exact h
  refine (congrArg (groupFaceForms t N b hoff hon (w+1) q)
    (exteriorResidueEquiv_class B u t hl hreg hlog hR hinj (w+1+q) w ht x (singleLift A m) hx)).trans ?_
  exact groupFaceForms_single t N b hoff hon T s

include hB in
/-- Restriction to the marked face, with zero component on every other face. -/
theorem exteriorResidue_normalClass (η : ⋀[A]^q Ω[A⁄K]) :
    E (normalClass u (normalBlock B T.1) ha q η) =
      Pi.single T (exteriorPullback K A (FaceRing t T.1.1) q η) := by
  let F := (E).toLinearMap.comp (normalClass u (normalBlock B T.1) ha q)
  let M := fun U : ActiveFace N (w+1) => ↥(⋀[FaceRing t U.1.1]^q Ω[FaceRing t U.1.1⁄K])
  let G := (LinearMap.single A M T).comp (exteriorPullback K A (FaceRing t T.1.1) q)
  have he : F = G := by
    let C := (b.exteriorPower q).reindex Set.powersetCard.ofFinEmbEquiv.symm
    apply C.ext
    intro v
    have hC : C v = exteriorPower.ιMulti A q (fun i => b (v i)) := by
      simp only [C, Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
        exteriorPower.ιMulti_family, Equiv.symm_apply_apply, Function.comp_def]
    rw [hC]
    by_cases h : ∀ i, v i ∉ T.1.1
    · let s : Fin q ↪o Survivor T.1.1 :=
        OrderEmbedding.ofStrictMono (fun i => ⟨v i,h i⟩) fun _ _ h => v.strictMono h
      exact extension_tangent b B u t N hB hoff hon hl hreg hlog hR hinj ht T ha s
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have hz : normalClass u (normalBlock B T.1) ha q
          (exteriorPower.ιMulti A q (fun i => b (v i))) = 0 := by
        let P := weight (K:=K) (A:=A) u (w+1+q) (w+1)
        let Q := weight (K:=K) (A:=A) u (w+1+q) w
        rw [← (classOf P Q).map_zero]
        exact congrArg (classOf P Q) (Subtype.ext (normalWedge_repeated b B t hB T.1 v i hi))
      rw [LinearMap.comp_apply,LinearMap.comp_apply,hz,map_zero,
        facePullback_repeated b t T.1.1 (fun i hi => hon i (T.2 hi)) v i hi,map_zero]
  exact LinearMap.congr_fun he η

end
end BinomialPowerSums.CrossingResidue
