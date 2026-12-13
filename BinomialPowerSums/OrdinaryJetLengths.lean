import BinomialPowerSums.OrdinaryJetPair
import BinomialPowerSums.SeedLogJoint
import BinomialPowerSums.SeedJetLengths
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Two initial jets at every ordinary stage

The prime-block computation separates each pair of jets over the field
of all derivatives at earlier indices, including all seed derivatives.
This gives a simultaneous lower bound for every actual relative degree
in a single ordinary family.
-/
namespace BinomialPowerSums.CompanionJets
open PrimeJet PrimeJet.SharedPrime
open scoped LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

theorem two_le_depth_of_pair {t : Set Label} {o : CompanionIndex t → ℕ} {i : CompanionIndex t}
    (h : AlgebraicIndependent (previous K derivatives o i)
      (fun k : Fin 2 => derivatives i k.val)) : 2 ≤ relativeDepth o i := by
  let E := previous K derivatives o i
  let T := IntermediateField.adjoin E (Set.range (derivatives i))
  let y (k : Fin 2) : T := ⟨derivatives i k.val,
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  have hi : AlgebraicIndependent E y := AlgebraicIndependent.of_comp T.val h
  have ht := hi.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at ht
  have hle := ht.trans_eq (relativeDepth_increments o i)
  exact_mod_cast hle

theorem seed_depth_ge_two {t : Set Label} (o : CompanionIndex t → ℕ)
    (i : CompanionIndex t) (hi : i.2.val = 0) (hmin : ∀ k, o i ≤ o k) :
    2 ≤ relativeDepth o i := by
  apply two_le_depth_of_pair
  have he : rows derivatives {j : CompanionIndex t | o j < o i} = ∅ := by
    ext a
    simp [rows,fun j => (hmin j).not_gt]
  rw [previous,he,IntermediateField.adjoin_empty]
  change AlgebraicIndependent (⊥ : IntermediateField K L)
    (fun k : Fin 2 => jet (i.1.val.companion i.2) k.val)
  rw [show i.2 = i.1.val.seedIndex from Fin.ext hi]
  exact (LucasRelations.seed_first_two _).extendScalars _

theorem ordinary_depth_ge_two {t : Set Label} (o : CompanionIndex t → ℕ)
    (i : CompanionIndex t) {s : ℕ} (hf : i.1.val = .ordinary s) (hi : 0 < i.2.val)
    (hprev : ∀ k, o k < o i → k.2.val = 0 ∨ stage k.1.val k.2.val < stage i.1.val i.2.val) :
    2 ≤ relativeDepth o i := by
  let E := previous K derivatives o i
  let B := field (baseRows i.2.val)
  have hle : E ≤ B := by
    apply IntermediateField.adjoin.mono
    rintro _ ⟨k,hk,n,rfl⟩
    rcases hprev k hk with hz|hl
    · exact .inl ⟨k.1.val,k.2,hz,n,rfl⟩
    · rw [congrArg (fun f => stage f i.2.val) hf] at hl
      exact .inr ⟨k.1.val,k.2,_,companion_row _ _,hl,n,rfl⟩
  have he : i.1.val.companion i.2 = Companions.ordinaryCompanion (s+3) i.2.val := by
    obtain ⟨⟨a,ha⟩,b⟩ := i
    change a = .ordinary s at hf
    subst a; rfl
  let B' := IntermediateField.extendScalars hle
  apply two_le_depth_of_pair
  change AlgebraicIndependent E (fun k : Fin 2 => jet (i.1.val.companion i.2) k.val)
  rw [he]
  have hp : AlgebraicIndependent B'
      (fun k : Fin 2 => jet (Companions.ordinaryCompanion (s+3) i.2.val) k.val) :=
    ordinary_jet_pair (s:=s+2) (by omega) hi
  exact hp.restrictScalars (algebraMap E B').injective

theorem ordinary_lengths_ge_two {s : ℕ} (i : CompanionIndex {Label.ordinary s}) :
    2 ≤ relativeDepth singletonOrder i := by
  by_cases hi : 0 < i.2.val
  · apply ordinary_depth_ge_two singletonOrder i (s:=s) i.1.property hi
    intro k hk
    right
    have he : k.1.val = i.1.val := congrArg Subtype.val (Subsingleton.elim k.1 i.1)
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨congrArg scale he, hk⟩)
  · exact seed_depth_ge_two singletonOrder i (by omega)
      (fun k => by unfold singletonOrder; omega)

/-- The value and first derivative of every companion, simultaneously,
for an arbitrary fixed ordinary exponent. -/
theorem ordinary_initial_pairs (s : ℕ) : AlgebraicIndependent K
    (fun a : CompanionIndex {Label.ordinary s} × Fin 2 => derivatives a.1 a.2.val) := by
  have h := (enumerated_basis {Label.ordinary s}).1
  have h' := h.map' (f := (jetField {Label.ordinary s}).val) Subtype.val_injective
  let e (a : CompanionIndex {Label.ordinary s} × Fin 2) :
      Σ i : CompanionIndex {Label.ordinary s}, Fin (relativeDepth enumeration i) :=
    ⟨a.1,⟨a.2.val,a.2.isLt.trans_le (by
      rw [singleton_enumeration_eq]; exact ordinary_lengths_ge_two _)⟩⟩
  have he : Function.Injective e := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have hij := congrArg Sigma.fst h
    change i=j at hij
    subst j
    have hkl := congrArg (fun a : Σ i : CompanionIndex {Label.ordinary s},
      Fin (relativeDepth enumeration i) => a.2.val) h
    exact Prod.ext rfl (Fin.ext hkl)
  exact h'.comp e he

theorem ordinary_trdeg_lower (s : ℕ) :
    (↑(2*(Label.ordinary s).width) : Cardinal) ≤
      Algebra.trdeg K (jetField {Label.ordinary s}) := by
  classical
  have ht : Algebra.trdeg K (jetField {Label.ordinary s}) =
      ↑(∑ i : CompanionIndex {Label.ordinary s}, relativeDepth singletonOrder i) :=
    (relativeDepth_increments singletonOrder).total (singletonOrder_injective _)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => ordinary_lengths_ge_two (s:=s) i)
  rw [Finset.sum_const,Finset.card_univ, nsmul_eq_mul] at h
  have hcard : Fintype.card (CompanionIndex {Label.ordinary s}) = (Label.ordinary s).width := by
    simp [CompanionIndex,Fintype.card_sigma]
  rw [hcard, mul_comm] at h
  rw [ht]
  exact_mod_cast h

end
end BinomialPowerSums.CompanionJets
