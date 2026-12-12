import BinomialPowerSums.CrossingResidueNormalization

/-! # Normalization of residue on a crossing chart

In the localized Kähler basis the ordered normal block consists exactly
of dlog of the corresponding equations. A wedge with this block first has
a single residue, namely the restriction to the chosen stratum. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary CrossingResidue
open scoped ExteriorAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 700000
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J → A) (u : J → Sˣ)
    (hr : ∀ j, algebraMap A S (r j) = (u j:S)) (hdt : ∀ j, b (normal j) = D K A (r j))
    (hinj : Function.Injective (algebraMap A S))
local notation "B" => logBasis p normal b u
local notation "t" => chartFactor normal r
local notation "N" => components normal

include hr hdt in
theorem logBasis_regularization (i : Fin d) :
    map K K A S (b i) = algebraMap A S (t i) • B i := by
  by_cases hi : ∃ j, normal j=i
  · obtain ⟨j,rfl⟩ := hi
    rw [hdt j,map_D,chartFactor_normal,hr,logBasis_normal p normal b r u hr hdt,dlog,← mul_smul,
      (u j).mul_inv,one_smul]
  · rw [chartFactor_other normal r i hi,map_one,one_smul,logBasis_other p normal b u i hi]

include hr hdt in
theorem normalBlock_mem {m : ℕ} (T : ActiveFace N m) (i : Fin m) :
    normalBlock B T.1 i ∈ logOne (A:=A) u := by
  have h := T.2 (T.1.1.orderEmbOfFin_mem T.1.2 i)
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h).2
  rw [normalBlock,← hj,logBasis_normal p normal b r u hr hdt]
  exact (le_sup_right : _ ≤ logOne (K:=K) (A:=A) u) (Submodule.subset_span ⟨j,rfl⟩)

/-- Poincaré residue of dlog of the ordered defining equations wedged
with the pullback of any ordinary exterior form on the ambient chart. -/
theorem gradedFaceForms_normalClass (w q : ℕ)
    (ht : ∀ s : Fin (w+1+q) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (T : ActiveFace N (w+1)) (η : ⋀[A]^q Ω[A⁄K]) :
    gradedFaceForms p normal b r u hr hdt hinj w q ht
      (normalClass u (normalBlock B T.1) (normalBlock_mem p normal b r u hr hdt T) q η) =
      Pi.single T (exteriorPullback K A (FaceRing t T.1.1) q η) := by
  unfold gradedFaceForms residueCoordinates
  exact exteriorResidue_normalClass b B u t N (logBasis_regularization p normal b r u hr hdt)
    _ _ _ _ _ _ hinj ht T _ η

end
end BinomialPowerSums.CartierCrossing
