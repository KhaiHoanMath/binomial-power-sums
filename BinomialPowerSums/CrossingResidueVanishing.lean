import BinomialPowerSums.CrossingResidueBasisExtension

/-! # Basis wedges with a direction normal to the face

Such a wedge restricts to zero since one coordinate is a defining
equation. Its extension by the normal logarithmic factors vanishes
already before passing to the weight quotient, by alternation. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
universe u
variable {K A S : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d p q : ℕ}

theorem normalWedge_repeated (b : Module.Basis (Fin d) A Ω[A⁄K])
    (B : Module.Basis (Fin d) S Ω[S⁄K]) (t : Fin d → A)
    (hB : ∀ i,map K K A S (b i)=algebraMap A S (t i) • B i)
    (T : {F : Finset (Fin d) // F.card=p}) (s : Fin q ↪o Fin d) (i : Fin q) (hi : s i ∈ T.1) :
    normalWedge (normalBlock B T) q (exteriorPower.ιMulti A q (fun j => b (s j))) = 0 := by
  have hs : s i ∈ Set.range (T.1.orderEmbOfFin T.2) := by rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨j,hj⟩ := hs
  let a := Fin.append (fun _ : Fin p => (1:S)) (fun j => algebraMap A S (t (s j)))
  let v := Fin.append (normalBlock B T) (fun j => B (s j))
  have he : Fin.append (normalBlock B T) (fun i => map K K A S (b (s i))) =
      fun j => a j • v j := by
    funext k
    induction k using Fin.addCases with
    | left k => simp [a,v]
    | right k => simp [a,v,hB]
  have hij : Fin.castAdd q j ≠ Fin.natAdd p i := by
    intro e
    have h : j.val = p+i.val := congrArg Fin.val e
    omega
  have h : v (Fin.castAdd q j) = v (Fin.natAdd p i) := by
    simp only [v,Fin.append_left,Fin.append_right,normalBlock,hj]
  rw [normalWedge_wedge,he,AlternatingMap.map_smul_univ,
    (exteriorPower.ιMulti S (p+q)).map_eq_zero_of_eq v h hij,smul_zero]

theorem facePullback_repeated (b : Module.Basis (Fin d) A Ω[A⁄K]) (t : Fin d → A)
    (T : Finset (Fin d)) (hb : ∀ i∈T,b i=D K A (t i))
    (s : Fin q ↪o Fin d) (i : Fin q) (hi : s i ∈ T) :
    exteriorPullback K A (FaceRing t T) q (exteriorPower.ιMulti A q (fun j => b (s j))) = 0 := by
  rw [exteriorPullback_wedge]
  apply (exteriorPower.ιMulti (FaceRing t T) q).map_coord_zero i
  have h : algebraMap A (FaceRing t T) (t (s i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨s i,hi,rfl⟩)
  rw [hb _ hi,map_D,h,map_zero]

end
end BinomialPowerSums.CrossingResidue
