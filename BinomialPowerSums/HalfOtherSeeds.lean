import BinomialPowerSums.HalfLengths
import BinomialPowerSums.SeedLogAll

/-! # Initial pairs over all other seed values

The simultaneous first derivative theorem supplies the two entries
of the seed row over the field of all other seed values. If the positive
pairs are independent over all seed derivatives, every initial pair may
therefore still be used over this smaller base.
-/

namespace BinomialPowerSums.CompanionJets
open PrimeJet AperySpace FactorCriterion
open scoped LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

def otherSeeds (f : Label) (g : {g : Label // g ≠ f}) : L :=
  series (g.val.companion g.val.seedIndex)

theorem seed_pair_other_seeds (f : Label) :
    AlgebraicIndependent (field (Set.range (otherSeeds f)))
      (fun k : Fin 2 ↦ jet (f.companion f.seedIndex) k.val) := by
  let e : Fin 2 ⊕ {g : Label // g ≠ f} → Unit ⊕ Label :=
    Sum.elim ![Sum.inr f,Sum.inl ()] (fun g ↦ .inr g.val)
  have he : Function.Injective e := by
    rintro (i|i) (j|j) h
    · fin_cases i <;> fin_cases j <;> simp_all [e]
    · fin_cases i
      · exact (j.property (Sum.inr.inj h).symm).elim
      · contradiction
    · fin_cases j
      · exact (i.property (Sum.inr.inj h)).elim
      · contradiction
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  have h : AlgebraicIndependent K (Sum.elim (fun k : Fin 2 ↦ jet (f.companion f.seedIndex) k.val)
      (otherSeeds f)) := by
    convert! (LucasRelations.seeds_with_one_derivative f).comp e he using 1
    funext i
    rcases i with i|i
    · fin_cases i <;> rfl
    · rfl
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp h).2

theorem all_pairs_of_positive_pairs (f : Label)
    (hp : AlgebraicIndependent (field seeds)
      (fun z : {i : Fin f.width // 0 < i.val} × Fin 2 ↦ jet (f.companion z.1.val) z.2.val)) :
    AlgebraicIndependent (field (Set.range (otherSeeds f)))
      (fun a : Fin f.width × Fin 2 ↦ jet (f.companion a.1) a.2.val) := by
  let E := field (Set.range (otherSeeds f))
  have hle : E ≤ field seeds := by
    apply IntermediateField.adjoin.mono
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,g.val.seedIndex,rfl,0,rfl⟩
  let B := IntermediateField.extendScalars hle
  let I := {i : Fin f.width // 0 < i.val}
  have hp' : AlgebraicIndependent B
      (fun z : I × Fin 2 ↦ jet (f.companion z.1.val) z.2.val) := hp
  have hm : Set.range (fun k : Fin 2 ↦ jet (f.companion f.seedIndex) k.val) ⊆
      Set.range (algebraMap B L) := by
    rintro _ ⟨k,rfl⟩
    have hmem : jet (f.companion f.seedIndex) k.val ∈ field seeds :=
      IntermediateField.subset_adjoin K seeds ⟨f,f.seedIndex,rfl,k.val,rfl⟩
    exact ⟨⟨jet (f.companion f.seedIndex) k.val,hmem⟩,rfl⟩
  have h := (seed_pair_other_seeds f).sumElim_of_tower (S := B) hm hp'
  let e (a : Fin f.width × Fin 2) : (I × Fin 2) ⊕ Fin 2 :=
    if ha : 0 < a.1.val then .inl (⟨a.1,ha⟩,a.2) else .inr a.2
  let d : (I × Fin 2) ⊕ Fin 2 → Fin f.width × Fin 2 :=
    Sum.elim (fun a ↦ (a.1.val,a.2)) (fun k ↦ (f.seedIndex,k))
  have hd : Function.LeftInverse d e := by
    intro a
    unfold e
    split
    · rfl
    · rename_i ha
      exact Prod.ext (Fin.ext (Nat.eq_zero_of_not_pos ha).symm) rfl
  convert! h.comp e hd.injective using 1
  funext a
  rw [Function.comp_apply]
  unfold e
  split
  · rfl
  · rename_i ha
    rw [show a.1 = f.seedIndex from Fin.ext (Nat.eq_zero_of_not_pos ha)]
    rfl

/-- Changing the rational basis preserves independence of initial
pairs over any intermediate field. -/
theorem pairs_representatives_over (f : Label) (E : IntermediateField K L)
    (h : AlgebraicIndependent E (fun a : Fin f.width × Fin 2 ↦ jet (f.companion a.1) a.2.val))
    (B : Module.Basis (Fin f.width) ℚ f.solutions) (U : Fin f.width → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent E (fun a : Fin f.width × Fin 2 ↦ jet (U a.1) a.2.val) := by
  apply independent_of_mem_adjoin h
  let A := Algebra.adjoin E (Set.range fun a : Fin f.width × Fin 2 ↦ jet (U a.1) a.2.val)
  rintro ⟨j,d⟩
  refine jet_mem_of_germ_mem_span (v := U) ?_ d.val (A.restrictScalars K) ?_
  · let x : f.solutions := ⟨_, f.companion_mem j⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨B.repr x, ?_⟩
    have he := congrArg f.solutions.subtype (B.sum_repr x)
    rw [map_sum] at he
    simpa only [hU, map_smul, Submodule.subtype_apply] using he
  · intro i k hk
    change jet (U i) k ∈ A
    exact Algebra.subset_adjoin ⟨⟨i,⟨k,hk.trans_lt d.isLt⟩⟩,rfl⟩

theorem minimal_pairs_other_seeds_of_positive_pairs (f : Label)
    (hp : AlgebraicIndependent (field seeds)
      (fun z : {i : Fin f.width // 0 < i.val} × Fin 2 ↦ jet (f.companion z.1.val) z.2.val))
    (Q : Fin (f.width+1) → K) (hl : Q (Fin.last _) ≠ 0) (hf : Ann Q f.source)
    (B : Module.Basis (Fin f.width) ℚ (rationalSolutions Q)) (U : Fin f.width → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent K (Sum.elim (fun a : Fin f.width × Fin 2 ↦ jet (U a.1) a.2.val)
      (otherSeeds f)) := by
  let E := field (Set.range (otherSeeds f))
  have h0 : AlgebraicIndependent K (otherSeeds f) :=
    (LucasRelations.seeds_with_one_derivative f).comp (fun g : {g : Label // g ≠ f} ↦
      Sum.inr g.val) (fun _ _ he ↦ Subtype.ext (Sum.inr.inj he))
  have transfer (A : Submodule ℚ SequenceGerm) (hA : A = f.solutions)
      (C : Module.Basis (Fin f.width) ℚ A) (hC : ∀ i, (U i : SequenceGerm) = (C i).val) :
      AlgebraicIndependent E (fun a : Fin f.width × Fin 2 ↦ jet (U a.1) a.2.val) := by
    subst A
    exact pairs_representatives_over f E (all_pairs_of_positive_pairs f hp) C U hC
  exact h0.sumElim (IntermediateField.algebraicIndependent_adjoin_iff.mp
    (transfer _ (f.solution_space _ hl hf) B hU))

end
end BinomialPowerSums.CompanionJets
