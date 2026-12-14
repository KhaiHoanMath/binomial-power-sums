import BinomialPowerSums.QuarticDixonDerivativeFields
import BinomialPowerSums.TripleTheorem

/-!
# The complete cubic jet block over the quartic--Dixon field

The already proved eleven-jet theorem separates the four ordinary cubic
jets from the complete ordinary quartic and signed cubic derivative field.
This supplies the relative input for arbitrary rational cubic germ families.
-/

namespace BinomialPowerSums.CubicRepresentativeDerivativeFields

open CompanionJets Companions AperySpace Filter Set RationalGermDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance cubicBaseFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

abbrev canonical (i : Fin 2) : ℕ → ℚ := ordinaryCompanion 3 i.val

def canonicalJets (p : Fin 2 × Fin 2) : L := jet (canonical p.1) p.2.val

theorem cubic_depth (i : Fin (Label.ordinary 0).width) : (Label.ordinary 0).depth i = 2 := by
  change Fin 2 at i
  fin_cases i <;> decide

/-- The complete Laurent-series derivative field of the ordinary quartic and
signed cubic canonical families. -/
def quarticDixon : IntermediateField K L := QuarticRepresentativeDerivativeFields.withDixon QuarticRepresentativeDerivativeFields.canonical

theorem canonical_generated :
    IntermediateField.adjoin K (range canonicalJets) = field canonical := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨(i,k.val),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    apply IntermediateField.adjoin.mono K _ _ ?_
      (QuarticJet.initial_mem (Label.ordinary 0)
        (by simp [QuarticJet.triple]) i k)
    rintro _ ⟨j,rfl⟩
    exact ⟨(i,⟨j.val,by simpa only [cubic_depth] using j.isLt⟩),rfl⟩

theorem quarticDixon_coordinates : QuarticRepresentativeDerivativeFields.HasCoordinates quarticDixon 7 := by
  have hm (i : Fin 2) : (QuarticRepresentativeDerivativeFields.canonical i : SequenceGerm) ∈
      Label.solutions (Label.ordinary 1) :=
    (Label.ordinary 1).companion_mem i
  have hd : QuarticRepresentativeDerivativeFields.spanDegree QuarticRepresentativeDerivativeFields.canonical = 5 := by
    have h := QuarticRepresentativeDerivativeFields.family_trdeg QuarticRepresentativeDerivativeFields.canonical hm
    rw [QuarticRepresentativeDerivativeFields.canonical_field,QuarticJet.trdeg] at h
    exact_mod_cast h.symm
  have h := QuarticRepresentativeDerivativeFields.withDixon_coordinates QuarticRepresentativeDerivativeFields.canonical hm
  rw [hd] at h
  exact h

theorem joint_field : field canonical ⊔ quarticDixon = jetField QuarticJet.triple := by
  change field canonical ⊔ (QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon ⊔ field QuarticRepresentativeDerivativeFields.canonical) = _
  rw [QuarticRepresentativeDerivativeFields.canonical_field]
  apply le_antisymm
  · apply sup_le
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨i,k⟩,rfl⟩
      exact IntermediateField.subset_adjoin K _
        ⟨⟨⟨Label.ordinary 0,Or.inl rfl⟩,i⟩,Set.mem_univ _,k,rfl⟩
    · apply sup_le
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨⟨_,k⟩,rfl⟩
        rw [QuarticRepresentativeDerivativeFields.dixon_eq_companion]
        exact IntermediateField.subset_adjoin K _
          ⟨⟨⟨Label.alternating 0,Or.inr (Or.inr rfl)⟩,
            (Label.alternating 0).seedIndex⟩,Set.mem_univ _,k,rfl⟩
      · apply IntermediateField.adjoin.mono
        rintro _ ⟨⟨r,i⟩,_,k,rfl⟩
        exact ⟨⟨⟨r.val,Or.inr (Or.inl r.property)⟩,i⟩,Set.mem_univ _,k,rfl⟩
  · have hc : field canonical ≤ field canonical ⊔
        (QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon ⊔
          jetField QuarticJet.labels) := le_sup_left
    have hd : QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon ≤
        field canonical ⊔
          (QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon ⊔
            jetField QuarticJet.labels) :=
      (show QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon ≤
        QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon ⊔
          jetField QuarticJet.labels from le_sup_left).trans le_sup_right
    have hq : jetField QuarticJet.labels ≤ field canonical ⊔
        (QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon ⊔
          jetField QuarticJet.labels) :=
      (show jetField QuarticJet.labels ≤
        QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon ⊔
          jetField QuarticJet.labels from le_sup_right).trans le_sup_right
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨⟨l,hl⟩,i⟩,_,k,rfl⟩
    rcases show l = .ordinary 0 ∨ l = .ordinary 1 ∨ l = .alternating 0 from hl with
      rfl|rfl|rfl
    · exact hc (IntermediateField.subset_adjoin K _ ⟨(i,k),rfl⟩)
    · exact hq (IntermediateField.subset_adjoin K _
        ⟨⟨⟨Label.ordinary 1,rfl⟩,i⟩,Set.mem_univ _,k,rfl⟩)
    · change Fin 1 at i
      fin_cases i
      apply hd
      change jet (alternatingCompanion 3 0) k ∈
        QuarticRepresentativeDerivativeFields.singleField QuarticRepresentativeDerivativeFields.dixon
      rw [← QuarticRepresentativeDerivativeFields.dixon_eq_companion]
      exact IntermediateField.subset_adjoin K _ ⟨((0 : Fin 1),k),rfl⟩

/-- All four canonical ordinary cubic jets remain independent over the
entire Laurent-series quartic--Dixon derivative field. -/
theorem canonical_independent_over : AlgebraicIndependent quarticDixon canonicalJets := by
  obtain ⟨x,_,hgen⟩ := quarticDixon_coordinates
  have hi : AlgebraicIndependent K (Sum.elim canonicalJets x) := by
    apply QuarticRepresentativeDerivativeFields.independent_of_field_trdeg
    rw [Set.Sum.elim_range,IntermediateField.adjoin_union,canonical_generated,hgen,
      joint_field,QuarticJet.Triple.eleven_jet_basis.2.2]
    norm_num
  have h := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hgen] at h
  exact h

/-- Bounded rational germ-span transfer also works over any intermediate
field containing the rational functions. Finite-prefix corrections remain
in the smaller rational-function field. -/
theorem jets_independent_over_of_germ_span (E : IntermediateField K L)
    {ι : Type*} [Fintype ι] (u v : ι → ℕ → ℚ) (n : ℕ)
    (hi : AlgebraicIndependent E (fun p : ι × Fin n => jet (u p.1) p.2.val))
    (hspan : ∀ i, (u i : SequenceGerm) ∈ germSpan v) :
    AlgebraicIndependent E (fun p : ι × Fin n => jet (v p.1) p.2.val) := by
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  apply independent_of_mem_adjoin ( «K» := E) ( «L» := L) (ι := ι × Fin n)
    (x := fun p : ι × Fin n => jet (u p.1) p.2.val)
    (y := fun p : ι × Fin n => jet (v p.1) p.2.val) hi
  rintro ⟨i,k⟩
  apply jet_mem_of_germ_mem_span (u := u i) (v := v) (hspan i) k.val
    ((Algebra.adjoin E (range fun p : ι × Fin n => jet (v p.1) p.2.val)).restrictScalars K)
  intro j l hl
  exact Algebra.subset_adjoin (R := E) (A := L)
    (s := range fun p : ι × Fin n => jet (v p.1) p.2.val)
    ⟨(j,⟨l,hl.trans_lt k.isLt⟩),rfl⟩

end
end BinomialPowerSums.CubicRepresentativeDerivativeFields
