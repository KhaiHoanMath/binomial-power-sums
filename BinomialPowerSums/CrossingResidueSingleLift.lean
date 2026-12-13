import BinomialPowerSums.CrossingResidueFaceCoordinates

/-! # The squarefree lift of a single ordered residue coefficient

A normal-first ordered basis form is represented by a single monomial,
with the sign of the shuffle. Reading back its residue squares that sign. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open scoped Classical
variable {A : Type*} [CommRing A] {d p q : ℕ}

def shuffleSign (m : MarkedWedge d p q) : ℤ := Equiv.Perm.sign (normalFirst m.2.1 m.2.2)

private theorem shuffleSign_sq (m : MarkedWedge d p q) : shuffleSign m * shuffleSign m = 1 := by
  unfold shuffleSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign (normalFirst m.2.1 m.2.2)) with h | h <;> simp [h]

/-- An array of coefficients lifting a single oriented basis coefficient. -/
def singleLift (A : Type*) [CommRing A] (m : MarkedWedge d p q)
    (s : Fin (p+q) ↪o Fin d) (T : SlotFamily (p+q) p) : A :=
  if (⟨s,⟨T.1,T.2.2⟩⟩ : MarkedWedge d p q) = m then shuffleSign m • (1:A) else 0

theorem faceLift_singleLift (m : MarkedWedge d p q) (f : FaceWedge d p q) :
    faceLift (singleLift A m) f = if f = normalFace d p q m then 1 else 0 := by
  obtain ⟨⟨s,⟨T,hT⟩⟩,rfl⟩ := (normalFace d p q).surjective f
  let U : SlotFamily (p+q) p := ⟨T,Finset.subset_univ _,hT⟩
  rw [faceLift_normalFace _ s U]
  change shuffleSign (⟨s,⟨T,hT⟩⟩ : MarkedWedge d p q) • singleLift A m s U = _
  by_cases h : (⟨s,⟨T,hT⟩⟩ : MarkedWedge d p q) = m
  · rw [singleLift,if_pos h,if_pos (congrArg (normalFace d p q) h),h,smul_smul,shuffleSign_sq,one_smul]
  · have he : normalFace d p q ⟨s,⟨T,hT⟩⟩ ≠ normalFace d p q m := fun e => h ((normalFace d p q).injective e)
    rw [singleLift,if_neg h,if_neg he,smul_zero]

theorem insertSum_singleLift (t : Fin d → A) (m : MarkedWedge d p q) (s : Fin (p+q) ↪o Fin d) :
    insertSum (fun i => t (s i)) Finset.univ p (singleLift A m s) =
      if s=m.1 then shuffleSign m • monomial (fun i => t (m.1 i)) Finset.univ m.2.1 else 0 := by
  change (∑ T : SlotFamily (p+q) p, monomial (fun i => t (s i)) Finset.univ T.1 *
    singleLift A m s T) = _
  by_cases h : s=m.1
  · subst s
    let U : SlotFamily (p+q) p := ⟨m.2.1,Finset.subset_univ _,m.2.2⟩
    rw [if_pos rfl,Finset.sum_eq_single U]
    · rw [singleLift,if_pos (show (⟨m.1,⟨U.1,U.2.2⟩⟩ : MarkedWedge d p q)=m from rfl),
        mul_smul_comm,mul_one]
    · intro T _ hT
      have h' : (⟨m.1,⟨T.1,T.2.2⟩⟩ : MarkedWedge d p q) ≠ m :=
        fun e => hT (Subtype.ext (congrArg (fun x : MarkedWedge d p q => x.2.1) e))
      rw [singleLift,if_neg h',mul_zero]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro T _
    have h' : (⟨s,⟨T.1,T.2.2⟩⟩ : MarkedWedge d p q) ≠ m :=
      fun e => h (congrArg Prod.fst e)
    rw [singleLift,if_neg h',mul_zero]

end
end BinomialPowerSums.CrossingResidue
