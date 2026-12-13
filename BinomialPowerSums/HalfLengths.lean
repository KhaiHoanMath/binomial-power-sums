import BinomialPowerSums.OrdinaryJetLengths

/-! # From half-prime pair estimates to initial jets at a single label

For the first positive alternating index we need independence only over
the field of seed derivatives. Higher indices may use the larger field
of earlier stages. Keeping the two inputs separate avoids any assumption
about the first alternating pair over positive ordinary companions.
-/

namespace BinomialPowerSums.CompanionJets
open PrimeJet Companions
open scoped LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

def FirstAlternatingPair : Prop :=
  ∀ s : ℕ, 3 ≤ s → AlgebraicIndependent (field seeds)
    (fun k : Fin 2 => jet (alternatingCompanion (s+1) 1) k.val)

def LaterAlternatingPairs : Prop :=
  ∀ s j : ℕ, 3 ≤ s → 2 ≤ j → j < (s+1)/2 →
    AlgebraicIndependent (field (seeds ∪ earlier (.alternating 0) j))
      (fun k : Fin 2 => jet (alternatingCompanion (s+1) j) k.val)

private theorem depth_from_subfield {t : Set Label} {o : CompanionIndex t → ℕ}
    {i : CompanionIndex t} (B : IntermediateField K L)
    (hle : previous K derivatives o i ≤ B)
    (hp : AlgebraicIndependent B (fun k : Fin 2 => derivatives i k.val)) :
    2 ≤ relativeDepth o i := by
  let E := previous K derivatives o i
  let B' := IntermediateField.extendScalars hle
  have hp' : AlgebraicIndependent B' (fun k : Fin 2 => derivatives i k.val) := hp
  exact two_le_depth_of_pair (hp'.restrictScalars (algebraMap E B').injective)

variable (hfirst : FirstAlternatingPair) (hlater : LaterAlternatingPairs)
include hfirst hlater

theorem alternating_depth_ge_two_of_pairs {t : Set Label} (o : CompanionIndex t → ℕ)
    (i : CompanionIndex t) {s : ℕ} (hf : i.1.val = .alternating s) (hi : 0 < i.2.val)
    (hprev : ∀ k, o k < o i → k.2.val = 0 ∨
      2 ≤ i.2.val ∧ stage k.1.val k.2.val < stage i.1.val i.2.val) :
    2 ≤ relativeDepth o i := by
  have hw : i.2.val < (s+3)/2 := i.2.isLt.trans_eq (congrArg Label.width hf)
  have hs : 3 ≤ s+2 := by omega
  have he : i.1.val.companion i.2 = alternatingCompanion (s+3) i.2.val := by
    obtain ⟨⟨a,ha⟩,b⟩ := i
    change a = .alternating s at hf
    subst a; rfl
  by_cases h1 : i.2.val = 1
  · apply depth_from_subfield (field seeds)
    · apply IntermediateField.adjoin.mono
      rintro _ ⟨k,hk,n,rfl⟩
      have hz := (hprev k hk).resolve_right (fun h => by omega)
      exact ⟨k.1.val,k.2,hz,n,rfl⟩
    · change AlgebraicIndependent _ (fun k : Fin 2 => jet (i.1.val.companion i.2) k.val)
      rw [he,h1]
      exact hfirst (s+2) hs
  · apply depth_from_subfield (field (seeds ∪ earlier (.alternating 0) i.2.val))
    · apply IntermediateField.adjoin.mono
      rintro _ ⟨k,hk,n,rfl⟩
      rcases hprev k hk with hz | ⟨_,hl⟩
      · exact .inl ⟨k.1.val,k.2,hz,n,rfl⟩
      · rw [congrArg (fun f => stage f i.2.val) hf] at hl
        exact .inr ⟨k.1.val,k.2,_,companion_row _ _,hl,n,rfl⟩
    · change AlgebraicIndependent _ (fun k : Fin 2 => jet (i.1.val.companion i.2) k.val)
      rw [he]
      exact hlater (s+2) i.2.val hs (by omega) hw

theorem alternating_lengths_ge_two_of_pairs {s : ℕ}
    (i : CompanionIndex {Label.alternating s}) : 2 ≤ relativeDepth singletonOrder i := by
  by_cases hi : 0 < i.2.val
  · apply alternating_depth_ge_two_of_pairs hfirst hlater singletonOrder i
      (s:=s) i.1.property hi
    intro k hk
    change k.2.val < i.2.val at hk
    by_cases h0 : k.2.val = 0
    · exact .inl h0
    refine .inr ⟨by omega, ?_⟩
    have he : k.1.val = i.1.val := congrArg Subtype.val (Subsingleton.elim k.1 i.1)
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨congrArg scale he, hk⟩)
  · exact seed_depth_ge_two singletonOrder i (by omega)
      (fun k => by unfold singletonOrder; omega)

theorem singleton_lengths_ge_two_of_pairs {f : Label} (i : CompanionIndex {f}) :
    2 ≤ relativeDepth singletonOrder i := by
  cases f with
  | ordinary s => exact ordinary_lengths_ge_two i
  | alternating s => exact alternating_lengths_ge_two_of_pairs hfirst hlater i

/-- Both initial jets of every companion, simultaneously, at a single label. -/
theorem singleton_initial_pairs_of_pairs (f : Label) : AlgebraicIndependent K
    (fun a : CompanionIndex {f} × Fin 2 => derivatives a.1 a.2.val) := by
  have h := (enumerated_basis {f}).1
  have h' := h.map' (f := (jetField {f}).val) Subtype.val_injective
  let e (a : CompanionIndex {f} × Fin 2) :
      Σ i : CompanionIndex {f}, Fin (relativeDepth enumeration i) :=
    ⟨a.1,⟨a.2.val,a.2.isLt.trans_le (by
      rw [singleton_enumeration_eq]; exact singleton_lengths_ge_two_of_pairs hfirst hlater _)⟩⟩
  have he : Function.Injective e := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have hij := congrArg Sigma.fst h
    change i=j at hij
    subst j
    have hkl := congrArg (fun a : Σ i : CompanionIndex {f},
      Fin (relativeDepth enumeration i) => a.2.val) h
    exact Prod.ext rfl (Fin.ext hkl)
  exact h'.comp e he

theorem singleton_trdeg_lower_of_pairs (f : Label) :
    (↑(2*f.width) : Cardinal) ≤
      Algebra.trdeg K (jetField {f}) := by
  classical
  have ht : Algebra.trdeg K (jetField {f}) =
      ↑(∑ i : CompanionIndex {f}, relativeDepth singletonOrder i) :=
    (relativeDepth_increments singletonOrder).total (singletonOrder_injective _)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => singleton_lengths_ge_two_of_pairs hfirst hlater (f:=f) i)
  rw [Finset.sum_const,Finset.card_univ, nsmul_eq_mul] at h
  have hcard : Fintype.card (CompanionIndex {f}) = f.width := by
    simp [CompanionIndex,Fintype.card_sigma]
  rw [hcard, mul_comm] at h
  rw [ht]
  exact_mod_cast h

theorem companion_pairs_of_pairs (f : Label) : AlgebraicIndependent K
    (fun a : Fin f.width × Fin 2 => jet (f.companion a.1) a.2.val) := by
  let e (a : Fin f.width × Fin 2) : CompanionIndex {f} × Fin 2 := (⟨⟨f,rfl⟩,a.1⟩,a.2)
  have he : Function.Injective e := by
    intro i j h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Fin.ext (congrArg (fun z => z.1.2.val) h)) h₂
  exact (singleton_initial_pairs_of_pairs hfirst hlater f).comp e he

end
end BinomialPowerSums.CompanionJets

namespace BinomialPowerSums.CompanionJets
open AperySpace FactorCriterion
open scoped LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

attribute [local instance 2000] Ring.toIntAlgebra

/-- For any truncation order, expressing a rational germ in terms of
other germs expresses its jet in the algebra generated by their jets
through the same order. Finite prefix changes are allowed throughout. -/
theorem jet_mem_of_germ_mem_span {ι : Type*} [Fintype ι] {u : ℕ → ℚ} {v : ι → ℕ → ℚ}
    (h : (u : SequenceGerm) ∈ Submodule.span ℚ (Set.range fun i ↦ (v i : SequenceGerm)))
    (d : ℕ) (A : Subalgebra K L) (hv : ∀ i k, k ≤ d → jet (v i) k ∈ A) :
    jet u d ∈ A := by
  induction d generalizing A with
  | zero => exact series_mem_of_germ_mem_span h A (fun i ↦ hv i 0 le_rfl)
  | succ n ih =>
    let B := Algebra.adjoin K {z | ∃ i k, k ≤ n ∧ jet (v i) k = z}
    have hb : jet u n ∈ B := ih B (fun i k hk ↦ Algebra.subset_adjoin ⟨i,k,hk,rfl⟩)
    have hs : ∀ z ∈ B, z ∈ A ∧ laurentD z ∈ A := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i,k,hk,rfl⟩ := ha
        rw [laurentD_jet]
        exact ⟨hv i k (by omega),hv i (k+1) (by omega)⟩
      | algebraMap b =>
        obtain ⟨c,hc⟩ := stable_ratfunc b
        rw [hc]
        exact ⟨A.algebraMap_mem b,A.algebraMap_mem c⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨A.add_mem hx.1 hy.1,A.add_mem hx.2 hy.2⟩
      | mul x y _ _ hx hy =>
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact ⟨A.mul_mem hx.1 hy.1,A.add_mem (A.mul_mem hx.1 hy.2) (A.mul_mem hy.1 hx.2)⟩
    rw [← laurentD_jet]
    exact (hs _ hb).2

/-- Uniform jet lengths are preserved by rational changes of basis
even if different representatives use different exceptional prefixes. -/
theorem uniform_jets_representatives (f : Label) (m : ℕ)
    (h : AlgebraicIndependent K (fun a : Fin f.width × Fin m => jet (f.companion a.1) a.2.val))
    (B : Module.Basis (Fin f.width) ℚ f.solutions) (U : Fin f.width → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent K (fun a : Fin f.width × Fin m => jet (U a.1) a.2.val) := by
  apply independent_of_mem_adjoin h
  rintro ⟨j,d⟩
  refine jet_mem_of_germ_mem_span (v := U) ?_ d.val _ ?_
  · let x : f.solutions := ⟨_, f.companion_mem j⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨B.repr x, ?_⟩
    have he := congrArg f.solutions.subtype (B.sum_repr x)
    rw [map_sum] at he
    simpa only [hU, map_smul, Submodule.subtype_apply] using he
  · intro i k hk
    exact Algebra.subset_adjoin ⟨⟨i,⟨k,hk.trans_lt d.isLt⟩⟩,rfl⟩

theorem uniform_jets_minimal (f : Label) (m : ℕ)
    (h : AlgebraicIndependent K (fun a : Fin f.width × Fin m => jet (f.companion a.1) a.2.val))
    (Q : Fin (f.width+1) → K) (hl : Q (Fin.last _) ≠ 0) (hf : Ann Q f.source)
    (B : Module.Basis (Fin f.width) ℚ (rationalSolutions Q)) (U : Fin f.width → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent K (fun a : Fin f.width × Fin m => jet (U a.1) a.2.val) := by
  have transfer (A : Submodule ℚ SequenceGerm) (hA : A = f.solutions)
      (C : Module.Basis (Fin f.width) ℚ A) (hC : ∀ i, (U i : SequenceGerm) = (C i).val) :
      AlgebraicIndependent K (fun a : Fin f.width × Fin m => jet (U a.1) a.2.val) := by
    subst A
    exact uniform_jets_representatives f m h C U hC
  exact transfer _ (f.solution_space _ hl hf) B hU

end
end BinomialPowerSums.CompanionJets
