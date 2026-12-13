import BinomialPowerSums.SignedPrescribedRecovery
import BinomialPowerSums.CoincidentOddInvariantTower

/-! # Prescribed mixed towers with an arbitrary alternating triple

At independently chosen positive indices, retain every admissible ordinary
exponent and an arbitrary prescribed alternating triple. At every higher
index, prescribed pairs of the corresponding sign may be added. The field
of coefficients contains all derivatives of all seeds; adjoining the seed
values gives the corresponding theorem over ℂ(z).
-/

namespace BinomialPowerSums.Coincident.PrescribedMixed
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open SignedPrescribed OddInvariantTower
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- The indices of the ordinary tail and the complete ordinary base stage. -/
abbrev OrdinaryIndex := (ℕ × Fin 2) ⊕ ℕ

/-- Recover a prescribed signed family while retaining every ordinary
exponent at a base stage and prescribed ordinary pairs at all higher stages. -/
theorem joint_from_differences {ι : Type*} [Finite ι]
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (s : ℕ) (t : ι → ℕ) (k : ℕ) (hk : 0 < k)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i)
    (hks : k < (s+1)/2) (hkt : ∀ i,k < (t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) k))
        (fun i ↦ rationalLift (ordinaryRational b P Q i))) := by
  let w := ordinaryRational b P Q
  have h := ordinary_tower_joint_invariants (differences s t) (differences_law s t)
    (differences_zero s t) hlin b hb P Q hpq
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (differences s t i))
        (fun i ↦ rationalLift (w i))) := by
    convert h.comp (Equiv.sumComm ι OrdinaryIndex) (Equiv.sumComm ι OrdinaryIndex).injective using 1
    funext z
    cases z <;> rfl
  have hbInv := SeedInvariantScalars.independent_of_joint w hswap
  have hSigned := relative_companions_from_differences w
    (ordinaryRational_half_constant b P Q) (ordinaryRational_half_supported b P Q)
    s t k hk hs ht hks hkt hbInv
  have hOrd : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (w i)) :=
    h.comp Sum.inl Sum.inl_injective
  have hm : Set.range (fun i ↦ rationalLift (w i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField w) (LaurentSeries ℂ)) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
  exact hOrd.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hSigned

/-- Three signed rows at index `k`, all ordinary exponents at index `b`,
and the two prescribed ordinary rows at every index above `b`. -/
def baseFamily (b : ℕ) (P Q : ℕ → ℕ) (s t u k : ℕ) : Fin 3 ⊕ OrdinaryIndex → LaurentSeries ℂ :=
  Sum.elim (fun i ↦ series (alternatingCompanion (![s,t,u] i+1) k))
    (fun i ↦ rationalLift (ordinaryRational b P Q i))

theorem base_independent (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (s t u k : ℕ) (hk : 0 < k) (hs : 3 ≤ s) (hst : s < t) (htu : t < u)
    (hks : k < (s+1)/2) :
    AlgebraicIndependent (field seeds) (baseFamily b P Q s t u k) := by
  have hlin : LinearIndependent ℚ (differences s ![t,u]) := by
    convert reduced_differences_independent (s:=s) (by omega) hst htu using 1
    funext i
    fin_cases i <;> rfl
  have h := joint_from_differences b hb P Q hpq s ![t,u] k hk (by omega)
    (by intro i; fin_cases i <;> dsimp <;> omega) hks
    (by intro i; fin_cases i <;> dsimp <;> omega) hlin
  let e := Equiv.sumCongr (finSuccEquiv 2) (Equiv.refl OrdinaryIndex)
  convert h.comp e e.injective using 1
  funext z
  cases z with
  | inl i =>
    fin_cases i
    · change series (alternatingCompanion (s+1) k) =
        (liftQ (mk (alternatingCompanion (s+1) k)) : LaurentSeries ℂ)
      exact (lift_mk (alternatingCompanion (s+1) k)).symm
    · change series (alternatingCompanion (t+1) k) =
        (liftQ (mk (alternatingCompanion (t+1) k)) : LaurentSeries ℂ)
      exact (lift_mk (alternatingCompanion (t+1) k)).symm
    · change series (alternatingCompanion (u+1) k) =
        (liftQ (mk (alternatingCompanion (u+1) k)) : LaurentSeries ℂ)
      exact (lift_mk (alternatingCompanion (u+1) k)).symm
  | inr i => rfl

private theorem below_mono {i j : ℕ} (hij : i ≤ j) : MixedPairs.below i ⊆ MixedPairs.below j := by
  rintro y (h|⟨f,k,u,hu,hk,d,rfl⟩)
  · exact .inl h
  refine .inr ⟨f,k,u,hu,hk.trans_le ?_,d,rfl⟩
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩))

private theorem alternating_mem {s i j : ℕ} (hs : 3 ≤ s)
    (hi : i < (s+1)/2) (hij : i < j) :
    series (alternatingCompanion (s+1) i) ∈ MixedPairs.below j := by
  let a := s-2
  have he : a+3=s+1 := by dsimp [a]; omega
  let q : Fin (Label.alternating a).width := ⟨i,by simp only [Label.width,he]; exact hi⟩
  have h : series (alternatingCompanion (a+3) i) ∈ MixedPairs.below j :=
    .inr ⟨_,q,_,companion_row _ _,Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hij⟩),0,rfl⟩
  rwa [he] at h

private theorem ordinary_mem {a i j : ℕ} (hi : i < (a+4)/2) :
    series (ordinaryCompanion (a+3) i) ∈ MixedPairs.below j := by
  let q : Fin (Label.ordinary a).width := ⟨i,hi⟩
  exact .inr ⟨_,q,_,companion_row _ _,
    Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),0,rfl⟩

/-- Two prescribed alternating exponents at every stage above `k`. -/
def alternatingTail (k : ℕ) (S T : ℕ → ℕ) (z : ℕ × Fin 2) : LaurentSeries ℂ :=
  series (alternatingCompanion (![S z.1,T z.1] z.2+4) (z.1+k+1))

theorem alternating_tail (k : ℕ) (hk : 0 < k) (S T : ℕ → ℕ)
    (hst : ∀ i,S i < T i) (hw : ∀ i,i+k+1 < (S i+4)/2) :
    AlgebraicIndependent (field (MixedPairs.below (k+1))) (alternatingTail k S T) := by
  refine independent_by_rank (κ:=Fin 2) id Function.injective_id
    (fun i a ↦ alternatingTail k S T (i,a)) (field (MixedPairs.below (k+1)))
    (fun i ↦ field (MixedPairs.below (i+k+1))) ?_ ?_ ?_
  · exact fun i ↦ IntermediateField.adjoin.mono _ _ _ (below_mono (by omega))
  · intro i
    have he : (fun a ↦ alternatingTail k S T (i,a)) =
        ![series (alternatingCompanion (S i+4) (i+k+1)),
          series (alternatingCompanion (T i+4) (i+k+1))] := by
      funext a
      fin_cases a <;> rfl
    rw [he]
    exact HalfBlocks.higher_pair (s:=S i+3) (t:=T i+3) (by omega)
      (Nat.add_lt_add_right (hst i) 3) (by omega) (hw i)
  · intro i a ha q
    change a < i at ha
    apply IntermediateField.subset_adjoin
    have hw' := hw a
    have hs' := hst a
    fin_cases q
    · exact alternating_mem (s:=S a+3) (by omega) hw' (by omega)
    · exact alternating_mem (s:=T a+3) (by omega) (by omega) (by omega)

theorem ordinary_tail_value (b : ℕ) (P Q : ℕ → ℕ) (i : ℕ) (a : Fin 2) :
    rationalLift (ordinaryRational b P Q (.inl (i,a))) =
      series (ordinaryCompanion (![P i,Q i] a+3) (i+b+1)) := by
  change (liftQ (mk (ordinaryCompanion (![P i,Q i] a+3) (i+b+1))) : LaurentSeries ℂ) = _
  exact lift_mk (ordinaryCompanion (![P i,Q i] a+3) (i+b+1))

theorem ordinary_base_value (b : ℕ) (P Q : ℕ → ℕ) (n : ℕ) :
    rationalLift (ordinaryRational b P Q (.inr n)) =
      series (ordinaryCompanion (n+2*b+1) b) := by
  change (liftQ (mk (ordinaryCompanion (n+2*b+1) b)) : LaurentSeries ℂ) = _
  exact lift_mk (ordinaryCompanion (n+2*b+1) b)

private theorem base_mem_below (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ)
    (hpq : ∀ i,P i < Q i) (hord : ∀ i,i+b+1 < (P i+4)/2)
    (s t u k : ℕ) (hs : 3 ≤ s) (hst : s < t) (htu : t < u)
    (hks : k < (s+1)/2) (z : Fin 3 ⊕ OrdinaryIndex) :
    baseFamily b P Q s t u k z ∈ MixedPairs.below (k+1) := by
  cases z with
  | inl a =>
    fin_cases a
    · exact alternating_mem hs hks (by omega)
    · exact alternating_mem (s:=t) (by omega) (by omega) (by omega)
    · exact alternating_mem (s:=u) (by omega) (by omega) (by omega)
  | inr a =>
    rcases a with (⟨i,q⟩|n)
    · change rationalLift (ordinaryRational b P Q (.inl (i,q))) ∈ _
      rw [ordinary_tail_value]
      have h₁ := hord i
      have h₂ := hpq i
      fin_cases q
      · exact ordinary_mem h₁
      · exact ordinary_mem (a:=Q i) (by omega)
    · change rationalLift (ordinaryRational b P Q (.inr n)) ∈ _
      rw [ordinary_base_value,show n+2*b+1=(n+2*b-2)+3 by omega]
      exact ordinary_mem (a:=n+2*b-2) (by omega)

/-- The signed tail, signed base triple, ordinary tail, and complete
ordinary base stage, in this order. -/
def family (b k s t u : ℕ) (P Q S T : ℕ → ℕ) :
    (ℕ × Fin 2) ⊕ (Fin 3 ⊕ ((ℕ × Fin 2) ⊕ ℕ)) → LaurentSeries ℂ :=
  Sum.elim (alternatingTail k S T) (baseFamily b P Q s t u k)

/-- All choices of exponents are prescribed. The two positive base
indices are independent, and both tails stay in their recurrence ranges. -/
theorem independent (b k s t u : ℕ) (P Q S T : ℕ → ℕ)
    (hb : 0 < b) (hk : 0 < k) (hs : 3 ≤ s) (hst : s < t) (htu : t < u)
    (hks : k < (s+1)/2) (hpq : ∀ i,P i < Q i)
    (hord : ∀ i,i+b+1 < (P i+4)/2)
    (hST : ∀ i,S i < T i) (halt : ∀ i,i+k+1 < (S i+4)/2) :
    AlgebraicIndependent (field seeds) (family b k s t u P Q S T) := by
  have hbase := base_independent b hb P Q hpq s t u k hk hs hst htu hks
  have hle : field seeds ≤ field (MixedPairs.below (k+1)) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (alternatingTail k S T) :=
    alternating_tail k hk S T hST halt
  have hm : Set.range (baseFamily b P Q s t u k) ⊆
      Set.range (algebraMap E (LaurentSeries ℂ)) := by
    rintro _ ⟨i,rfl⟩
    have hi : baseFamily b P Q s t u k i ∈ field (MixedPairs.below (k+1)) :=
      IntermediateField.subset_adjoin (RatFunc ℂ) (MixedPairs.below (k+1))
        (base_mem_below b hb P Q hpq hord s t u k hs hst htu hks i)
    exact ⟨⟨_,hi⟩,rfl⟩
  exact hbase.sumElim_of_tower (S:=E) hm htail

/-- Retain every ordinary and alternating seed value over ℂ(z), together
with the complete prescribed mixed tower. -/
theorem with_all_seeds (b k s t u : ℕ) (P Q S T : ℕ → ℕ)
    (hb : 0 < b) (hk : 0 < k) (hs : 3 ≤ s) (hst : s < t) (htu : t < u)
    (hks : k < (s+1)/2) (hpq : ∀ i,P i < Q i)
    (hord : ∀ i,i+b+1 < (P i+4)/2)
    (hST : ∀ i,S i < T i) (halt : ∀ i,i+k+1 < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (family b k s t u P Q S T)
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (independent b k s t u P Q S T hb hk hs hst htu hks hpq hord hST halt)
  rintro _ ⟨f,rfl⟩
  have hi : series (f.companion f.seedIndex) ∈ field seeds :=
    IntermediateField.subset_adjoin (RatFunc ℂ) seeds ⟨f,f.seedIndex,rfl,0,rfl⟩
  exact ⟨⟨_,hi⟩,rfl⟩

end
end BinomialPowerSums.Coincident.PrescribedMixed
