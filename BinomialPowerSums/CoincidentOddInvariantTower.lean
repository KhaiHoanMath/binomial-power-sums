import BinomialPowerSums.CoincidentMixedInvariants

/-!
# Ordinary towers retaining arbitrary odd harmonic invariants

Zero-constant odd-digit series are integral through every moving window
bounded by `p+1`. The two ordinary prime jumps therefore survive after
these invariants and every lower ordinary derivative have been adjoined.
This keeps a prescribed signed reference available throughout the tower.
-/

namespace BinomialPowerSums.Coincident.OddInvariantTower

open PowerSeries Filter PrimeJet SharedPrime CompanionJets Companions HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ
local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := L) fun _ => rfl
variable {κ : Type*}

/-- The zero constant coefficient delays the first odd jump past every
window whose center is at most `p+1`. -/
theorem odd_supported_moving {f : ℚ⟦X⟧} (hf : OddDigitLaw.EventualLaw f)
    (hz : coeff 0 f=0) (M : ℕ → ℕ) (hM : ∀ p, M p ≤ p+1) (k : ℕ) :
    Supported M k (rationalLift f) := by
  refine ⟨f,?_,rfl⟩
  intro d
  have hb := hf.before 1 (by
    intro i hi
    have he : i=0 := by omega
    simpa only [he] using hz)
  filter_upwards [hb,eventually_gt_atTop (2*d+7)] with p h hp hprime _ n hn
  have hm := hM p
  rw [h hprime n (by unfold OddDigitLaw.index; omega)]
  exact Nat.zero_le _

def base (v : κ → ℚ⟦X⟧) (j : ℕ) : Set L :=
  (seeds ∪ lower j) ∪ Set.range (fun i => rationalLift (v i))

theorem base_mono (v : κ → ℚ⟦X⟧) {j k : ℕ} (hjk : j ≤ k) :
    base v j ⊆ base v k := by
  rintro y ((hy|⟨s,i,d,hi,rfl⟩)|hv)
  · exact .inl (.inl hy)
  · exact .inl (.inr ⟨s,i,d,hi.trans_le hjk,rfl⟩)
  · exact .inr hv

theorem seed_le_base (v : κ → ℚ⟦X⟧) (j : ℕ) :
    field seeds ≤ field (base v j) :=
  IntermediateField.adjoin.mono _ _ _ (fun _ h => .inl (.inl h))

theorem base_supported (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hz : ∀ i, coeff 0 (v i)=0)
    {j k : ℕ} (M : ℕ → ℕ) (hM : ∀ p, M p ≤ p+1) (hk : 2*(j-1) ≤ k) :
    ∀ y ∈ base v j, Supported M k y := by
  rintro y (hy|⟨i,rfl⟩)
  · exact lower_supported hM hk y hy
  · exact odd_supported_moving (hv i) (hz i) M hM k

/-- A prescribed ordinary pair at any positive index remains independent
over all lower ordinary derivatives and all chosen odd differences. -/
theorem ordinary_pair_over_base (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hz : ∀ i, coeff 0 (v i)=0)
    {s t j : ℕ} (hs : 2 ≤ s) (hst : s < t) (hj : 0 < j) :
    AlgebraicIndependent (field (base v j))
      ![series (ordinaryCompanion (s+1) j),series (ordinaryCompanion (t+1) j)] := by
  apply recover_pair hs hst (seed_le_base v j)
  apply pair
  · exact (W_weak (by omega : 1 ≤ s) hst hj).over_field (tendsto_pivot s t j)
      (base_supported v hv hz _ (fun p => (pivot_bounds _ _ _ p).2) le_rfl)
  · apply over_adjoin
    apply (U_jump s hj).over_field tendsto_id
    rintro y (hy|hy)
    · exact base_supported v hv hz id (fun p => Nat.le_succ p) (by omega) y hy
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact W_supported _ _ hj

theorem ordinary_tail_over_base (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hz : ∀ i, coeff 0 (v i)=0)
    (b : ℕ) (P Q : ℕ → ℕ) (hpq : ∀ i, P i < Q i) :
    AlgebraicIndependent (field (base v (b+1))) (MixedPairs.ordinaryTail b P Q) := by
  refine independent_by_rank (κ := Fin 2) id Function.injective_id
    (fun i k => MixedPairs.ordinaryTail b P Q (i,k)) (field (base v (b+1)))
    (fun i => field (base v (i+b+1))) ?_ ?_ ?_
  · intro i
    exact IntermediateField.adjoin.mono _ _ _ (base_mono v (by omega))
  · intro i
    exact ordinary_pair_over_base v hv hz (s := P i+2) (t := Q i+2)
      (j := i+b+1) (by omega) (Nat.add_lt_add_right (hpq i) 2) (by omega)
  · intro i l hl k
    change l < i at hl
    apply IntermediateField.subset_adjoin
    fin_cases k
    · exact .inl (.inr ⟨P l+2,l+b+1,0,by omega,rfl⟩)
    · exact .inl (.inr ⟨Q l+2,l+b+1,0,by omega,rfl⟩)

/-- All ordinary companions at index `b`, followed by a prescribed pair
at every higher index, as actual rational power series. -/
def ordinaryRational (b : ℕ) (P Q : ℕ → ℕ) : (ℕ × Fin 2) ⊕ ℕ → ℚ⟦X⟧ :=
  Sum.elim (fun z => U ((![P z.1,Q z.1] z.2)+2) (z.1+b+1))
    (fun n => U (n+2*b) b)

theorem ordinaryRational_half_constant (b : ℕ) (P Q : ℕ → ℕ)
    (i : (ℕ × Fin 2) ⊕ ℕ) : HalfBlocks.First (ordinaryRational b P Q i) 0 := by
  cases i <;> exact CrossConstants.ordinary_half_constant _ _

theorem ordinaryRational_half_supported (b : ℕ) (P Q : ℕ → ℕ)
    (i : (ℕ × Fin 2) ⊕ ℕ) :
    Supported HalfBlocks.m 0 (rationalLift (ordinaryRational b P Q i)) := by
  cases i <;> exact CrossConstants.ordinary_supported_half _ _

/-- Retain all odd invariants in one independent family with every
ordinary exponent at index `b` and prescribed pairs above that index. -/
theorem ordinary_tower_joint_invariants (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hz : ∀ i, coeff 0 (v i)=0)
    (hlin : LinearIndependent ℚ v) (b : ℕ) (hb : 0 < b)
    (P Q : ℕ → ℕ) (hpq : ∀ i, P i < Q i) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (ordinaryRational b P Q i))
        (fun i => rationalLift (v i))) := by
  let E : IntermediateField (field seeds) L :=
    IntermediateField.extendScalars (seed_le_base v (b+1))
  have hi := MixedOddInvariants.all_ordinary_joint_invariants v hv hz hlin b hb
  have hm : Set.range (Sum.elim
      (fun n : ℕ => series (ordinaryCompanion (n+2*b+1) b))
      (fun i => rationalLift (v i))) ⊆ Set.range (algebraMap E L) := by
    rintro _ ⟨(n|i),rfl⟩
    · have hn : series (ordinaryCompanion (n+2*b+1) b) ∈ field (base v (b+1)) :=
        IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨n+2*b,b,0,by omega,rfl⟩))
      exact ⟨(⟨_,hn⟩ : E),rfl⟩
    · have hi : rationalLift (v i) ∈ field (base v (b+1)) :=
        IntermediateField.subset_adjoin _ _ (.inr ⟨i,rfl⟩)
      exact ⟨(⟨_,hi⟩ : E),rfl⟩
  have ht : AlgebraicIndependent E (MixedPairs.ordinaryTail b P Q) :=
    ordinary_tail_over_base v hv hz b P Q hpq
  have h := hi.sumElim_of_tower (S := E) hm ht
  convert h.comp (Equiv.sumAssoc (ℕ × Fin 2) ℕ κ)
    (Equiv.sumAssoc (ℕ × Fin 2) ℕ κ).injective using 1
  funext z
  rcases z with ((⟨i,k⟩|n)|i)
  · fin_cases k
    · change (liftQ (mk (ordinaryCompanion (P i+3) (i+b+1))) : L) =
        series (ordinaryCompanion (P i+3) (i+b+1))
      exact lift_mk (ordinaryCompanion (P i+3) (i+b+1))
    · change (liftQ (mk (ordinaryCompanion (Q i+3) (i+b+1))) : L) =
        series (ordinaryCompanion (Q i+3) (i+b+1))
      exact lift_mk (ordinaryCompanion (Q i+3) (i+b+1))
  · change (liftQ (mk (ordinaryCompanion (n+2*b+1) b)) : L) =
      series (ordinaryCompanion (n+2*b+1) b)
    exact lift_mk (ordinaryCompanion (n+2*b+1) b)
  · rfl

end
end BinomialPowerSums.Coincident.OddInvariantTower
