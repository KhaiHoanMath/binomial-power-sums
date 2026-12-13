import BinomialPowerSums.QuarticJetPair

/-! # Rational generation by the prescribed initial jets

For any subcollection of the ordinary cubic, alternating cubic and
ordinary quartic, every higher derivative is a rational expression in
the initial tuple. The quartic seed uses the quadratic first integral.
For all the remaining rows the order bound already suffices.
-/

namespace BinomialPowerSums.QuarticJet

open CompanionJets Companions
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

abbrev triple : Set Label := {Label.ordinary 0,Label.ordinary 1,Label.alternating 0}

private theorem full_or_seed (l : Label) (hl : l ∈ triple) (i : Fin l.width) :
    l.order ≤ l.depth i ∨ (l = .ordinary 1 ∧ i.val = 0) := by
  rcases show l = .ordinary 0 ∨ l = .ordinary 1 ∨ l = .alternating 0 from hl with rfl|rfl|rfl
  · change Fin 2 at i
    fin_cases i <;> simp [Label.depth,Label.order,Label.homogeneous,Label.correction,Label.exponent]
  · change Fin 2 at i
    fin_cases i <;> simp [Label.depth,Label.order,Label.homogeneous,Label.correction,Label.exponent]
  · change Fin 1 at i
    fin_cases i
    simp [Label.depth,Label.order,Label.homogeneous,Label.correction,Label.exponent]

theorem initial_mem (l : Label) (hl : l ∈ triple) (i : Fin l.width) (k : ℕ) :
    jet (l.companion i) k ∈ IntermediateField.adjoin K
      (Set.range (fun n : Fin (l.depth i) ↦ jet (l.companion i) n.val)) := by
  rcases full_or_seed l hl i with h|⟨rfl,h⟩
  · obtain ⟨m,hm,A,hA,b,he⟩ := jet_equation l i
    refine IntermediateField.adjoin.mono _ _ _ ?_ (jet_mem_of_equation _ A hA b he k)
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨n.val,n.isLt.trans_le (hm.trans h)⟩,rfl⟩
  · have hi : i = (Label.ordinary 1).seedIndex := Fin.ext h
    subst i
    let E := IntermediateField.adjoin K
      (Set.range (fun n : Fin 2 ↦ jet (ordinaryCompanion 4 0) n.val))
    have hf : f ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_range_self (0 : Fin 2))
    have hd : laurentD f ∈ E := by
      change laurentD (jet (ordinaryCompanion 4 0) 0) ∈ E
      rw [laurentD_jet]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self (1 : Fin 2))
    have hs : S ≤ E := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      rcases show z = f ∨ z = t from hz with rfl|rfl
      · exact hf
      · rw [t,δ,Derivation.smul_apply,smul_eq_mul,← inc_Xr]
        exact E.div_mem (E.mul_mem (E.algebraMap_mem Xr) hd) hf
    exact hs (seed_mem k)

theorem generates_of_subset {s : Set Label} (hs : s ⊆ triple) :
    IntermediateField.adjoin K (Set.range (jetTuple s)) = ⊤ := by
  apply IntermediateField.lift_injective (jetField s)
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨l,i⟩,_,k,rfl⟩
    refine IntermediateField.adjoin.mono _ _ _ ?_ (initial_mem l.val (hs l.property) i k)
    rintro _ ⟨n,rfl⟩
    let z : JetIndex s := ⟨⟨l,i⟩,n⟩
    exact ⟨jetTuple s z,Set.mem_range_self z,rfl⟩

theorem generates : IntermediateField.adjoin K (Set.range (jetTuple labels)) = ⊤ := by
  apply generates_of_subset
  exact fun _ h ↦ Or.inr (Or.inl h)

theorem Pair.generates :
    IntermediateField.adjoin K (Set.range (jetTuple Pair.family)) = ⊤ := by
  apply generates_of_subset
  exact fun _ h ↦ Or.inr h

end
end BinomialPowerSums.QuarticJet
