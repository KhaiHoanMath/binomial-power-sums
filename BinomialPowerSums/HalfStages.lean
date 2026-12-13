import BinomialPowerSums.HalfLengths

/-! # Simultaneous pairs over the field of all seed derivatives

Attach independent tuples in increasing order of a rank. Each step uses
a field containing the base and all entries of strictly smaller rank.
For the companion application, ranks are the prime-denominator stages.
-/

namespace BinomialPowerSums.CompanionJets
open PrimeJet PrimeJet.SharedPrime Companions
open scoped LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- Block independence for arbitrary, possibly infinite, ranked families. -/
theorem independent_by_rank {ι κ α : Type} [LinearOrder α] (r : ι → α)
    (hr : Function.Injective r) (x : ι → κ → L) (A : IntermediateField K L)
    (B : ι → IntermediateField K L) (hAB : ∀ i, A ≤ B i)
    (hx : ∀ i, AlgebraicIndependent (B i) (x i))
    (hmem : ∀ i b, r b < r i → ∀ k, x b k ∈ B i) :
    AlgebraicIndependent A (fun z : ι × κ ↦ x z.1 z.2) := by
  classical
  have hfin (t : Finset ι) :
      AlgebraicIndependent A (fun z : ↥t × κ ↦ x z.1.val z.2) := by
    induction t using Finset.induction_on_max_value r with
    | empty =>
      exact algebraicIndependent_empty_type_iff.mpr (algebraMap A L).injective
    | insert a t ha hmax ht =>
      let C := IntermediateField.extendScalars (hAB a)
      have hpair : AlgebraicIndependent C (x a) := hx a
      have hm : Set.range (fun z : ↥t × κ ↦ x z.1.val z.2) ⊆ Set.range (algebraMap C L) := by
        rintro _ ⟨⟨⟨b,hb⟩,k⟩,rfl⟩
        have hlt : r b < r a := (hmax b hb).lt_of_ne fun h ↦ ha (hr h ▸ hb)
        exact ⟨⟨_,hmem a b hlt k⟩,rfl⟩
      have hsum := ht.sumElim_of_tower (S := C) hm hpair
      let e (z : ↥(insert a t : Finset ι) × κ) : κ ⊕ (↥t × κ) :=
        if h : z.1.val = a then .inl z.2
        else .inr (⟨z.1.val,(Finset.mem_insert.mp z.1.property).resolve_left h⟩,z.2)
      let d : κ ⊕ (↥t × κ) → ι × κ := Sum.elim (fun k ↦ (a,k)) (fun z ↦ (z.1.val,z.2))
      have hd (z : ↥(insert a t : Finset ι) × κ) : d (e z) = (z.1.val,z.2) := by
        unfold e
        split
        · rename_i h
          exact Prod.ext h.symm rfl
        · rfl
      have he : Function.Injective e := by
        intro i j h
        have heq := (hd i).symm.trans ((congrArg d h).trans (hd j))
        have h₂ := congrArg Prod.snd heq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) h₂
      convert! hsum.comp e he using 1
      funext z
      rw [Function.comp_apply]
      unfold e
      split
      · rename_i h
        change x z.1.val z.2 = x a z.2
        rw [h]
      · rfl
  refine algebraicIndependent_of_finite_type fun s hs ↦ ?_
  let t := (hs.image Prod.fst).toFinset
  let e (z : s) : ↥t × κ :=
    (⟨z.val.1,(hs.image Prod.fst).mem_toFinset.mpr ⟨z.val,z.property,rfl⟩⟩,z.val.2)
  have he : Function.Injective e := by
    intro i j h
    have h₂ := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.val) h) h₂)
  exact (hfin t).comp e he

/-- The field for index one of the alternating family excludes positive
ordinary stages. Everywhere else all earlier stages may be included. -/
def pairRows (f : Label) (j : ℕ) : Set L :=
  if scale f = 2 ∧ j = 1 then seeds else seeds ∪ earlier f j

variable (hfirst : FirstAlternatingPair) (hlater : LaterAlternatingPairs)
include hfirst hlater

theorem positive_pair_of_pairs (f : Label) (j : Fin f.width) (hj : 0 < j.val) :
    AlgebraicIndependent (field (pairRows f j.val))
      (fun k : Fin 2 ↦ jet (f.companion j) k.val) := by
  cases f with
  | ordinary s =>
    rw [pairRows,if_neg (fun h => absurd h.1 (show (1 : ℕ) ≠ 2 by decide))]
    exact ordinary_jet_pair (s:=s+2) (by omega) hj
  | alternating s =>
    have hw : j.val < (s+3)/2 := j.isLt
    have hs : 3 ≤ s+2 := by omega
    change AlgebraicIndependent (field (pairRows (.alternating s) j.val))
      (fun k : Fin 2 ↦ jet (alternatingCompanion (s+3) j.val) k.val)
    by_cases h : j.val = 1
    · rw [h,pairRows,if_pos ⟨rfl,rfl⟩]
      exact hfirst (s+2) hs
    · rw [pairRows,if_neg (fun h' => h h'.2)]
      exact hlater (s+2) j.val hs (by omega) hw

/-- Stages may come from different exponents. The first positive
alternating stage, when used, must be the earliest one. -/
theorem distinct_stage_pairs_of_pairs {ι : Type} (F : ι → Label) (J : ∀ i, Fin (F i).width)
    (hpos : ∀ i, 0 < (J i).val)
    (hdist : Function.Injective (fun i ↦ stage (F i) (J i).val))
    (hmin : ∀ i, scale (F i) = 2 → (J i).val = 1 →
      ∀ b, stage (F i) (J i).val ≤ stage (F b) (J b).val) :
    AlgebraicIndependent (field seeds)
      (fun z : ι × Fin 2 ↦ jet ((F z.1).companion (J z.1)) z.2.val) := by
  refine independent_by_rank (κ := Fin 2) (fun i ↦ stage (F i) (J i).val) hdist
    (fun i k ↦ jet ((F i).companion (J i)) k.val) (field seeds)
    (fun i ↦ field (pairRows (F i) (J i).val))
    ?_ (fun i ↦ positive_pair_of_pairs hfirst hlater (F i) (J i) (hpos i)) ?_
  · intro i
    apply IntermediateField.adjoin.mono
    unfold pairRows
    split
    · exact Set.Subset.refl _
    · exact Set.subset_union_left
  · intro i b hb k
    apply IntermediateField.subset_adjoin
    rw [pairRows,if_neg (fun h ↦ (hmin i h.1 h.2 b).not_gt hb)]
    exact .inr ⟨F b,J b,_,companion_row _ _,hb,k.val,rfl⟩

/-- In a single family, choose a possibly different exponent for every
positive index. Value and first derivative are simultaneously independent
over the field generated by every derivative of every seed. -/
theorem same_scale_pairs_of_pairs {ι : Type} (F : ι → Label) (J : ∀ i, Fin (F i).width)
    (hpos : ∀ i, 0 < (J i).val) (hdist : Function.Injective (fun i ↦ (J i).val))
    (hscale : ∀ i b, scale (F i) = scale (F b)) :
    AlgebraicIndependent (field seeds)
      (fun z : ι × Fin 2 ↦ jet ((F z.1).companion (J z.1)) z.2.val) := by
  apply distinct_stage_pairs_of_pairs hfirst hlater F J hpos
  · intro i b h
    exact hdist (congrArg (fun y : ℕ ×ₗ ℕ ↦ (ofLex y).2) h)
  · intro i _ hi b
    by_cases he : i = b
    · exact he ▸ le_rfl
    have hn : (J i).val ≠ (J b).val := fun h ↦ he (hdist h)
    have hp := hpos b
    exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨hscale i b,by omega⟩))

end
end BinomialPowerSums.CompanionJets
