import BinomialPowerSums.CoincidentMixedCompanions
import BinomialPowerSums.CoincidentEveryIndex
import BinomialPowerSums.CoincidentOddRank

/-! # Two infinite selected companion families at arbitrary fixed indices

Both actual families occur simultaneously, and the two positive companion
indices may be prescribed independently. All exponents are selected by
proved infinite-rank arguments and lie in their recurrence ranges.
This does not quantify over arbitrary prescribed exponent sequences.
-/
namespace BinomialPowerSums.Coincident.MixedEveryIndex
open PowerSeries Filter Companions CompanionJets PrimeJet HarmonicDigits SignedHarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem exists_odd_tail (k : ℕ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i,4 ≤ s i) ∧
      (∀ i,k < (s i+1)/2) ∧ LinearIndependent ℚ (fun i ↦ halfAffine (s i)) := by
  obtain ⟨e,he,hr,hlin⟩ := OddHarmonicRank.exists_independent_affine
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop he.nat_tendsto_atTop
  let a := e ∘ φ
  have ha : StrictMono a := hm
  have hab (i : ℕ) : i+4 ≤ a i := by
    induction i with
    | zero => exact hr (φ 0)
    | succ i ih =>
      have h := ha (Nat.lt_succ_self i)
      simp only [Nat.succ_eq_add_one] at h ⊢
      omega
  refine ⟨fun i ↦ a (i+2*k),fun _ _ h ↦ ha (Nat.add_lt_add_right h _),
    fun i ↦ hr (φ (i+2*k)),fun i ↦ ?_,?_⟩
  · have h := hab (i+2*k)
    change k < (a (i+2*k)+1)/2
    omega
  · exact (hlin.comp φ hφ.injective).comp (fun i ↦ i+2*k)
      (fun _ _ h ↦ Nat.add_right_cancel h)

/-- Independently prescribe the ordinary and alternating positive indices.
There are two strictly increasing infinite exponent selections whose
actual companions are jointly independent over all seed derivatives. -/
theorem exists_joint_infinite (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    ∃ r t : ℕ → ℕ, StrictMono r ∧ StrictMono t ∧
      (∀ i,3 ≤ r i ∧ j < (r i+1)/2) ∧ (∀ i,3 ≤ t i ∧ k < t i/2) ∧
      AlgebraicIndependent (field seeds)
        (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) j))
          (fun i ↦ series (alternatingCompanion (t i) k))) := by
  obtain ⟨s,hs,h4,hks,hlin⟩ := exists_odd_tail k
  refine ⟨EveryIndex.exponents j,fun i ↦ s i+1,EveryIndex.exponents_strictMono j,
    fun _ _ h ↦ Nat.add_lt_add_right (hs h) 1,?_,?_,?_⟩
  · intro i
    exact ⟨(by decide : 3 ≤ 5).trans (EveryIndex.exponents_ge_five j i),
      EveryIndex.in_recurrence_range j i⟩
  · intro i
    refine ⟨?_,hks i⟩
    change 3 ≤ s i+1
    have := h4 i
    omega
  · exact MixedCompanions.joint_of_linearIndependent (EveryIndex.exponents j) s j k hj hk
      (EveryIndex.exponents_ge_five j) (fun i ↦ (by decide : 2 ≤ 4).trans (h4 i)) hks
      (EveryIndex.invariant_independent j) hlin

/-- An arbitrary requested finite multiplicity in each family, at any
independently prescribed pair of positive companion indices. -/
theorem arbitrarily_many_in_both_families (j k N M : ℕ) (hj : 0 < j) (hk : 0 < k) :
    ∃ r : Fin N → ℕ, ∃ t : Fin M → ℕ, Function.Injective r ∧ Function.Injective t ∧
      (∀ i,3 ≤ r i ∧ j < (r i+1)/2) ∧ (∀ i,3 ≤ t i ∧ k < t i/2) ∧
      AlgebraicIndependent (field seeds)
        (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) j))
          (fun i ↦ series (alternatingCompanion (t i) k))) := by
  obtain ⟨r,t,hr,ht,hrb,htb,h⟩ := exists_joint_infinite j k hj hk
  refine ⟨fun i ↦ r i.val,fun i ↦ t i.val,hr.injective.comp Fin.val_injective,
    ht.injective.comp Fin.val_injective,fun i ↦ hrb i.val,fun i ↦ htb i.val,?_⟩
  convert h.comp (Sum.map (fun i : Fin N ↦ i.val) (fun i : Fin M ↦ i.val))
    (Sum.map_injective.mpr ⟨Fin.val_injective,Fin.val_injective⟩) using 1
  funext z
  cases z <;> rfl

/-- Both infinite repeated-index families coexist with every seed value
over the original rational-function field. -/
theorem exists_joint_with_all_seeds (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    ∃ r t : ℕ → ℕ, StrictMono r ∧ StrictMono t ∧
      (∀ i,3 ≤ r i ∧ j < (r i+1)/2) ∧ (∀ i,3 ≤ t i ∧ k < t i/2) ∧
      AlgebraicIndependent (RatFunc ℂ)
        (Sum.elim
          (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) j))
            (fun i ↦ series (alternatingCompanion (t i) k)))
          (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨r,t,hr,ht,hrb,htb,h⟩ := exists_joint_infinite j k hj hk
  refine ⟨r,t,hr,ht,hrb,htb,?_⟩
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _ h
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.MixedEveryIndex
