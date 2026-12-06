import BinomialPowerSums.CrossingResidueCoefficients
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Grouping the terms of the exterior differential by residue face

Inserting an unmarked direction into a marked wedge can be indexed first
by the omitted slot, or first by the component subset in the larger
wedge. The finite sums agree with those two orders. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open scoped Classical
variable {n w : ℕ}

abbrev SlotFamily (n w : ℕ) := Stratum (Finset.univ : Finset (Fin n)) w

/-- Keep every marked component while inserting one new regular direction. -/
def insertMarked (i : Fin (n+1)) (T : SlotFamily n w) : SlotFamily (n+1) w :=
  ⟨T.1.map i.succAboveEmb,Finset.subset_univ _,(Finset.card_map _).trans T.2.2⟩

theorem insertMarked_avoids (i : Fin (n+1)) (T : SlotFamily n w) : i∉(insertMarked i T).1 := by
  rintro hi
  obtain ⟨k,_,h⟩ := Finset.mem_map.mp hi
  exact i.succAbove_ne k h

private def omitSlots (i : Fin (n+1)) (T : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun j => i.succAbove j∈T)

private theorem omitSlots_map (i : Fin (n+1)) (T : Finset (Fin (n+1))) (hi : i∉T) :
    (omitSlots i T).map i.succAboveEmb=T := by
  ext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · constructor
    · rintro h
      obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
      exact (i.succAbove_ne j e).elim
    · exact fun hx => (hi hx).elim
  · change i.succAboveEmb j∈(omitSlots i T).map i.succAboveEmb ↔ _
    rw [Finset.mem_map']
    simp [omitSlots]

/-- Delete any unmarked direction, retaining the cardinality and the order
of the logarithmic positions. -/
def omitMarked (i : Fin (n+1)) (T : SlotFamily (n+1) w) (hi : i∉T.1) : SlotFamily n w :=
  ⟨omitSlots i T.1,Finset.subset_univ _,by rw [← Finset.card_map (f:=i.succAboveEmb),omitSlots_map i T.1 hi,T.2.2]⟩

theorem mem_omitMarked (i : Fin (n+1)) (T : SlotFamily (n+1) w) (hi : i∉T.1) (j:Fin n) :
    j∈(omitMarked i T hi).1 ↔ i.succAbove j∈T.1 := by simp [omitMarked,omitSlots]

theorem insert_omitMarked (i : Fin (n+1)) (T : SlotFamily (n+1) w) (hi : i∉T.1) :
    insertMarked i (omitMarked i T hi)=T := Subtype.ext (omitSlots_map i T.1 hi)

/-- The two possible indices of a differential cofactor. -/
def residueIncidence (n w : ℕ) : (Fin (n+1) × SlotFamily n w) ≃
    ((T : SlotFamily (n+1) w) × {i : Fin (n+1) // i∉T.1}) where
  toFun p := ⟨insertMarked p.1 p.2,⟨p.1,insertMarked_avoids p.1 p.2⟩⟩
  invFun p := (p.2.1,omitMarked p.2.1 p.1 p.2.2)
  left_inv p := by
    rcases p with ⟨i,T⟩
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    apply Finset.map_injective i.succAboveEmb
    exact omitSlots_map i (insertMarked i T).1 (insertMarked_avoids i T)
  right_inv p := by
    rcases p with ⟨T,⟨i,hi⟩⟩
    have h : insertMarked i (omitMarked i T hi)=T := Subtype.ext (omitSlots_map i T.1 hi)
    exact Sigma.ext h ((Subtype.heq_iff_coe_eq (fun x => by change x∉(insertMarked i (omitMarked i T hi)).1 ↔ x∉T.1; rw [h])).mpr rfl)

theorem sum_residueIncidence {A : Type*} [AddCommMonoid A] (F : Fin (n+1) → SlotFamily n w → A) :
    (∑ i,∑ T,F i T) = ∑ T : SlotFamily (n+1) w,∑ i : {j : Fin (n+1) // j∉T.1},
      F i.1 (omitMarked i.1 T i.2) := by
  rw [← Fintype.sum_prod_type',← Fintype.sum_sigma']
  exact (residueIncidence n w).symm.sum_comp (fun p => F p.1 p.2) |>.symm

end
end BinomialPowerSums.CrossingResidue
