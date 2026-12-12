import BinomialPowerSums.CrossingResidueCochainCoordinates
import BinomialPowerSums.CrossingResidueOrderedFace

/-! # Oriented lifts of the residue coordinates

The coefficients on a fixed face may be lifted before taking the quotient.
In these lifts, the normal-first shuffle converts the unmarked-slot
differential into the shifted tangential differential, on the nose. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open ProductLogResidue.SplitLaurent RelativeTopDeRham KaehlerDifferential
open scoped Classical ExteriorAlgebra
variable {d w q : ℕ}

/-- The change of indices taking a marked wedge to a face and an
increasing sequence of surviving covectors on it. -/
def normalFace (d w q : ℕ) : MarkedWedge d w q ≃ FaceWedge d w q :=
  (markedWedgeEquiv d w q).trans (faceWedgeEquiv d w q).symm

theorem normalFace_apply (s : Fin (w+q) ↪o Fin d) (T : SlotFamily (w+q) w) :
    normalFace d w q ⟨s,⟨T.1,T.2.2⟩⟩ =
      ⟨⟨T.1.map s.toEmbedding,(Finset.card_map _).trans T.2.2⟩,survivorWedge s T.1 T.2.2⟩ := by
  unfold normalFace
  rw [Equiv.trans_apply,marked_as_face,Equiv.symm_apply_apply]

/-- Omit a tangential index without changing the chosen face. -/
def tangentDelete (f : FaceWedge d w (q+1)) (i : Fin (q+1)) : FaceWedge d w q :=
  ⟨f.1,i.succAboveOrderEmb.trans f.2⟩

private theorem faceWedge_ext (f g : FaceWedge d w q) (h : f.1.1 = g.1.1)
    (he : ∀ j, (f.2 j).1 = (g.2 j).1) : f = g := by
  obtain ⟨F,f⟩ := f
  obtain ⟨G,g⟩ := g
  have e : F=G := Subtype.ext h
  subst G
  exact congrArg (Sigma.mk F) (DFunLike.ext _ _ (fun j => Subtype.ext (he j)))

private theorem delete_tangent (ℓ : Fin (q+1)) (i : Fin q) :
    (Fin.natAdd w ℓ).succAbove (Fin.natAdd w i) = Fin.natAdd w (ℓ.succAbove i) := by
  apply Fin.ext
  by_cases h : i.castSucc < ℓ
  · have h' : (Fin.natAdd w i).castSucc < Fin.natAdd w ℓ := Nat.add_lt_add_left h w
    rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.succAbove_of_castSucc_lt _ _ h']
    rfl
  · have h' : Fin.natAdd w ℓ ≤ (Fin.natAdd w i).castSucc := Nat.add_le_add_left (le_of_not_gt h) w
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),Fin.succAbove_of_le_castSucc _ _ h']
    rfl

theorem normalFace_delete (s : Fin (w+(q+1)) ↪o Fin d) (T : SlotFamily (w+(q+1)) w)
    (ℓ : Fin (q+1)) (k : Fin (w+(q+1))) (hk : normalFirst T.1 T.2.2 (Fin.natAdd w ℓ) = k)
    (h : k ∉ T.1) :
    tangentDelete (normalFace d w (q+1) ⟨s,⟨T.1,T.2.2⟩⟩) ℓ =
      normalFace d w q ⟨omitDirection s k,⟨(omitMarked k T h).1,(omitMarked k T h).2.2⟩⟩ := by
  rw [normalFace_apply s T,normalFace_apply _ (omitMarked k T h)]
  apply faceWedge_ext
  · have e := congrArg Subtype.val (insert_omitMarked k T h)
    change T.1.map s.toEmbedding = (omitMarked k T h).1.map (omitDirection s k).toEmbedding
    refine (congrArg (fun U => Finset.map s.toEmbedding U) e.symm).trans ?_
    exact Finset.map_map k.succAboveEmb s.toEmbedding _
  · intro j
    have he := normalFirst_delete T.1 (omitMarked k T h).1 T.2.2 (omitMarked k T h).2.2 k ℓ hk
      (mem_omitMarked k T h) (Fin.natAdd w j)
    rw [delete_tangent] at he
    exact congrArg s he


private def unmarkedOrder (T : SlotFamily (w+q) w) : Fin q ≃ {i : Fin (w+q) // i ∉ T.1} :=
  Equiv.ofBijective
    (fun j => ⟨normalFirst T.1 T.2.2 (Fin.natAdd w j), normalFirst_right T.1 T.2.2 j⟩)
    ⟨fun _ _ h => Fin.ext <| Nat.add_left_cancel <| congrArg Fin.val <|
      (normalFirst T.1 T.2.2).injective <| congrArg Subtype.val h,
      fun i => by
        obtain ⟨j,hj⟩ := (normalFirst_survives T.1 T.2.2).mp i.2
        exact ⟨j,Subtype.ext hj⟩⟩

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- For each ordered face wedge, orient the lifted coefficient by the sign
of the permutation putting the marked positions first. -/
def faceLift (c : (s : Fin (w+q) ↪o Fin d) → SlotFamily (w+q) w → A)
    (f : FaceWedge d w q) : A :=
  let m := (normalFace d w q).symm f
  (Equiv.Perm.sign (normalFirst m.2.1 m.2.2) : ℤ) • c m.1 ⟨m.2.1,Finset.subset_univ _,m.2.2⟩

theorem faceLift_normalFace (c : (s : Fin (w+q) ↪o Fin d) → SlotFamily (w+q) w → A)
    (s : Fin (w+q) ↪o Fin d) (T : SlotFamily (w+q) w) :
    faceLift c (normalFace d w q ⟨s,⟨T.1,T.2.2⟩⟩) =
      (Equiv.Perm.sign (normalFirst T.1 T.2.2) : ℤ) • c s T := by
  simp only [faceLift,Equiv.symm_apply_apply]

/-- The differential of the oriented lift is the signed tangential
differential, before quotienting by the equations defining the face. -/
theorem faceLift_d (b : Module.Basis (Fin d) A Ω[A⁄K])
    (c : (s : Fin (w+q) ↪o Fin d) → SlotFamily (w+q) w → A)
    (f : FaceWedge d w (q+1)) :
    faceLift (w:=w) (q:=q+1) (residueCoefficientD b c) f =
      (-1:ℤ)^w • ∑ i : Fin (q+1), (-1:ℤ)^i.val •
        frameDerivative b (f.2 i).1 (faceLift c (tangentDelete f i)) := by
  obtain ⟨⟨s,⟨T,hT⟩⟩,rfl⟩ := (normalFace d w (q+1)).surjective f
  let M : SlotFamily (w+(q+1)) w := ⟨T, Finset.subset_univ _,hT⟩
  rw [faceLift_normalFace _ s M,residueCoefficientD,Finset.smul_sum,Finset.smul_sum]
  refine (Fintype.sum_equiv (unmarkedOrder M).symm _ _ ?_)
  intro k
  obtain ⟨i,rfl⟩ := (unmarkedOrder M).surjective k
  rw [Equiv.symm_apply_apply]
  let j := unmarkedOrder M i
  let U := omitMarked j.1 M j.2
  have hj : normalFirst M.1 M.2.2 (Fin.natAdd w i) = j.1 := rfl
  rw [normalFace_delete s M i j.1 hj j.2,faceLift_normalFace _ _ U,normalFace_apply s M,map_zsmul,
    smul_smul,smul_smul,smul_smul]
  have he := congrArg Units.val (normalFirst_differential_sign M.1 U.1 M.2.2 U.2.2 j.1 i hj
    (mem_omitMarked j.1 M j.2))
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] at he
  rw [he]
  rfl

end
end BinomialPowerSums.CrossingResidue
