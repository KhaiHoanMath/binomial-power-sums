import BinomialPowerSums.SignedFreedomRank
import BinomialPowerSums.SignedFreedomJumps
import BinomialPowerSums.SignedFreedomTowerElimination
import BinomialPowerSums.SignedFreedomTowerMixed

/-!
# The corrected pair and all odd harmonic quotients

The odd differences have no denominator until the second half-prime
window. They can therefore be kept during the two full-prime jumps.
A single half-prime jump then puts back the omitted odd reference.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open Finset PowerSeries Filter Companions Coincident HarmonicDigits SignedHarmonicDigits
  SignedPrescribed CompanionJets PrimeJet SharedPrime
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι : Type*} {s t : ℕ}

/-- The extra first-index rows are indexed by two tags. -/
def pair (s t : ℕ) : Fin 2 → ℚ⟦X⟧ := ![corrected s,corrected t]

theorem corrected_fixed (hs : 3 ≤ s) :
    WeightedHalfPrimeBlocks.First 1 (corrected s) 0 :=
  .of_half (CrossConstants.half_constant_of_before_prime (initial_integral hs))

theorem corrected_supported (hs : 3 ≤ s) :
    Supported HalfBlocks.m 0 (rationalLift (corrected s)) := by
  refine ⟨_,?_,rfl⟩
  intro d
  filter_upwards [corrected_jump hs,eventually_gt_atTop (2*d+3)] with p h ho hp _ n hn
  rw [(h hp).1 n (by change n < p; unfold HalfBlocks.m at hn; omega)]
  exact Nat.zero_le _

private theorem odd_late {x : ℚ⟦X⟧} (h : OddDigitLaw.EventualLaw x)
    (hz : coeff 0 x = 0) : Supported (fun p => p+1) 0 (rationalLift x) := by
  refine ⟨x,?_,rfl⟩
  intro d
  have h₀ : ∀ i < 1,coeff i x = 0 := by
    intro i hi
    rwa [show i = 0 by omega]
  filter_upwards [h.before 1 h₀,eventually_gt_atTop (2*d+5)] with p h ho hp _ n hn
  rw [h hp n (by unfold OddDigitLaw.index; omega)]
  exact Nat.zero_le _

private theorem corrected_extend (hs : 3 ≤ s) (hst : s < t) (v : ι → ℚ⟦X⟧)
    (hv : ∀ i,OddDigitLaw.EventualLaw (v i)) (hz : ∀ i,coeff 0 (v i) = 0)
    (hi : AlgebraicIndependent E (fun i => rationalLift (v i))) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (v i))
      (fun i => rationalLift (pair s t i))) := by
  let w := corrected s - corrected t
  let f := fun i => rationalLift (v i)
  have hw : AlgebraicIndependent E (fun o : Option ι => o.elim (rationalLift w) f) := by
    apply (hi.option_iff_transcendental _).mpr
    apply over_adjoin
    apply (difference_jump hs hst).over_field (tendsto_add_atTop_nat _)
    rintro z (h|⟨i,rfl⟩)
    · exact seeds_uniform _ _ _ h
    · exact odd_late (hv _) (hz _)
  have ha : AlgebraicIndependent E (fun o : Option (Option ι) =>
      o.elim (rationalLift (corrected s)) (fun a => a.elim (rationalLift w) f)) := by
    apply (hw.option_iff_transcendental _).mpr
    apply over_adjoin
    apply (corrected_jump hs).over_field tendsto_id
    rintro z (h|⟨(_|i),rfl⟩)
    · exact seeds_uniform _ _ _ h
    · exact ⟨_,difference_supported hs hst,rfl⟩
    · obtain ⟨u,hu,he⟩ := CrossConstants.odd_supported_full (hv i) (hz i)
      refine ⟨u,?_,he⟩
      intro d
      filter_upwards [hu d] with p h hp hd n hn
      exact (h hp hd n hn).trans (by unfold allowance; split <;> omega)

  let swap : Option (Option ι) → Option (Option ι)
    | none => some none
    | some none => none
    | some (some i) => some (some i)
  have hswap : Function.Involutive swap := by rintro (_|(_|i)) <;> rfl
  let g := fun a : Option ι => a.elim (rationalLift (corrected s)) f
  have ha' : AlgebraicIndependent E (fun o : Option (Option ι) =>
      o.elim (rationalLift w) g) := by
    convert ha.comp swap hswap.injective using 1
    funext z
    rcases z with _|(_|i) <;> rfl
  have h := Tower.replace_one g _ (rationalLift (corrected t)) ha' (by
    intro B hb hB
    rw [show w = corrected s - corrected t from rfl,map_sub]
    exact B.sub_mem (hB none) hb)
  let q : ι ⊕ Fin 2 → Option (Option ι) := Sum.elim (fun i => some (some i))
    (fun i => if i=0 then some none else none)
  have hq : Function.Injective q := by
    rintro (i|i) (j|j) he
    · simp [q] at he
      rw [he]
    · fin_cases j <;> simp [q] at he
    · fin_cases i <;> simp [q] at he
    · fin_cases i <;> fin_cases j <;> simp [q] at he ⊢
  have hfun : Sum.elim f (fun i => rationalLift (pair s t i)) =
      (fun o : Option (Option ι) => o.elim (rationalLift (corrected t)) g) ∘ q := by
    funext z
    rcases z with i|i
    · rfl
    · fin_cases i <;> rfl
  rw [show (fun i => rationalLift (v i)) = f from rfl,hfun]
  exact h.comp q hq

private theorem lifted_reference {n : ℕ} (hs : 3 ≤ s) (hst : s < t)
    (e : Fin (n+1) → ℕ) (he : ∀ i,3 ≤ e i) (hi : Function.Injective e) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (e i)))
      (fun i => rationalLift (pair s t i))) := by
  let v := pair s t
  let q := fun i : Fin n => e i.succ
  let u := differences (e 0) q
  have hl : LinearIndependent ℚ u :=
    differences_of_reduced_independence e (reduced_independent e he hi)
  have ha := corrected_extend hs hst u (differences_law _ _) (differences_zero _ _)
    (OddDigitLaw.independent_of_linearIndependent u (differences_law _ _) hl)
  have hmem (i) : Supported HalfBlocks.m 0 (rationalLift (v i)) := by
    fin_cases i
    · exact corrected_supported hs
    · exact corrected_supported (hs.trans hst.le)
  have hred := relative_reduced_family v hmem (e 0) q
    (SeedInvariantScalars.independent_of_joint v ha)
  have hw : AlgebraicIndependent E (fun i => rationalLift (v i)) :=
    ha.comp Sum.inr Sum.inr_injective
  have hm : Set.range (fun i => rationalLift (v i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField v) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem v i⟩,rfl⟩
  have hsum := hw.sumElim_of_tower (S:=SeedInvariantScalars.extendedField v) hm hred
  let a := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl (Fin 2))
  convert hsum.comp a a.injective using 1
  funext z
  cases z with
  | inl i => refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  | inr i => rfl


private theorem corrected_fin {n : ℕ} (hs : 3 ≤ s) (hst : s < t)
    (e : Fin n → ℕ) (he : ∀ i,3 ≤ e i) (hi : Function.Injective e) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (e i)))
      (fun i => rationalLift (pair s t i))) := by
  cases n with
  | succ n => exact lifted_reference hs hst e he hi
  | zero =>
    have h := lifted_reference (n:=0) hs hst (fun _ => 3) (fun _ => le_rfl)
      (fun i j _ => Fin.ext (by omega))
    let q : Fin 0 ⊕ Fin 2 → Fin 1 ⊕ Fin 2 := Sum.map (fun i => nomatch i) id
    have hq : Function.Injective q := Sum.map_injective.mpr ⟨(fun i => nomatch i),Function.injective_id⟩
    convert h.comp q hq using 1
    funext z
    rcases z with i|i
    · exact Fin.elim0 i
    · rfl

theorem corrected_pair (hs : 3 ≤ s) (hst : s < t) (e : ι → ℕ) (he : ∀ i,3 ≤ e i)
    (hi : Function.Injective e) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (e i)))
      (fun i => rationalLift (pair s t i))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T hT
  let A : Set ι := Sum.inl ⁻¹' T
  have hA : A.Finite := hT.preimage Sum.inl_injective.injOn
  let := hA.fintype
  let E' := Fintype.equivFin A
  let f : Fin (Fintype.card A) → ι := Subtype.val ∘ E'.symm
  have hf : Function.Injective f := Subtype.val_injective.comp E'.symm.injective
  have h := corrected_fin hs hst (e ∘ f) (fun i => he _) (hi.comp hf)
  let q : T → Fin (Fintype.card A) ⊕ Fin 2
    | ⟨Sum.inl i,ht⟩ => Sum.inl (E' ⟨i,ht⟩)
    | ⟨Sum.inr i,_⟩ => Sum.inr i
  have hq : Function.Injective q := by
    have hval (z : T) : Sum.map f id (q z)=z.val := by
      rcases z with ⟨i|i,_⟩
      · simp [q,f]
      · rfl
    intro x y hxy
    apply Subtype.ext
    rw [← hval,← hval,hxy]
  convert h.comp q hq using 1
  funext z
  rcases z with ⟨i|i,_⟩
  · simp [q,f]
  · rfl

end
end BinomialPowerSums.SignedFreedom.Digits
