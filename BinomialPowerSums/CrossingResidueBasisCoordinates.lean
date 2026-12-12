import BinomialPowerSums.CrossingResidueBasisExtension

/-! # Kronecker coefficients of a normal extension -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
universe u
variable {K A S : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d p q : ℕ}

theorem normalWedge_coordinates (b : Module.Basis (Fin d) A Ω[A⁄K])
    (B : Module.Basis (Fin d) S Ω[S⁄K]) (t : Fin d → A)
    (hB : ∀ i,map K K A S (b i)=algebraMap A S (t i) • B i) (m : MarkedWedge d p q)
    (s : Fin (p+q) ↪o Fin d) :
    formCoordinates B (p+q)
      (normalWedge (normalBlock B (normalFace d p q m).1) q (tangentWedge b (normalFace d p q m))) s =
      algebraMap A S (insertSum (fun j => t (s j)) Finset.univ p (singleLift A m s)) := by
  let E := (B.exteriorPower (p+q)).reindex Set.powersetCard.ofFinEmbEquiv.symm
  have e : exteriorPower.ιMulti S (p+q) (fun i => B (m.1 i)) = E m.1 := by
    simp only [E,Module.Basis.reindex_apply,Equiv.symm_symm,exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply,Function.comp_def]
  have he : formCoordinates B (p+q) (E m.1) s = if m.1=s then 1 else 0 := E.equivFun_self _ _
  rw [normalWedge_basis b B t hB,e,map_zsmul,map_smul,Pi.smul_apply,Pi.smul_apply,he,insertSum_singleLift]
  by_cases h : m.1=s
  · rw [if_pos h,if_pos h.symm,smul_eq_mul,mul_one,map_zsmul]
  · rw [if_neg h,if_neg (Ne.symm h),smul_zero,smul_zero,map_zero]

theorem groupFaceForms_single (t : Fin d → A) (N : Finset (Fin d))
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (ht : ∀ i∉N, t i=1) (hb : ∀ i∈N, b i=D K A (t i))
    (T : ActiveFace N p) (s : Fin q ↪o Survivor T.1.1) :
    groupFaceForms t N b ht hb p q
        (faceClasses t (singleLift A ((normalFace d p q).symm ⟨T.1,s⟩))) =
      Pi.single T (exteriorPullback K A (FaceRing t T.1.1) q (tangentWedge b ⟨T.1,s⟩)) := by
  funext U
  let E := faceExteriorCoframe t U.1.1 b (fun i hi => hb i (U.2 hi)) q
  apply E.equivFun.injective
  funext j
  rw [groupFaceForms_coordinates,faceLift_singleLift,Equiv.apply_symm_apply]
  by_cases h : T=U
  · subst T
    have e : exteriorPullback K A (FaceRing t U.1.1) q (tangentWedge b ⟨U.1,s⟩) = E s := by
      simp only [tangentWedge,exteriorPullback_wedge,E,faceExteriorCoframe,Module.Basis.reindex_apply,
        Equiv.symm_symm,exteriorPower.basis_apply,exteriorPower.ιMulti_family,
        Equiv.symm_apply_apply,Function.comp_def,faceCoframe_apply]
    rw [Pi.single_eq_same,e,E.equivFun_self]
    by_cases hs : s=j
    · subst j
      simp
    · have hne : (⟨U.1,j⟩ : FaceWedge d p q) ≠ ⟨U.1,s⟩ :=
        fun h => hs ((Sigma.mk.inj h).2 |> eq_of_heq).symm
      rw [if_neg hs,if_neg hne,map_zero]
  · have hne : (⟨U.1,j⟩ : FaceWedge d p q) ≠ ⟨T.1,s⟩ :=
      fun e => h (Subtype.ext (congrArg Sigma.fst e.symm))
    rw [if_neg hne,map_zero,Pi.single_eq_of_ne (Ne.symm h),map_zero]
    rfl

end
end BinomialPowerSums.CrossingResidue
