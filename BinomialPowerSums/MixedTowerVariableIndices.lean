import BinomialPowerSums.MixedVariableUniform
import BinomialPowerSums.CoincidentOddInvariantTower
import BinomialPowerSums.PrescribedMixedTower

/-! # Individually prescribed signed indices over repeated ordinary blocks

The ordinary family consists of every admissible exponent at one positive base
index and two independently prescribed exponents at each larger index.
Exponents may recur at different indices. This entire family is retained
while recovering a finite signed family at individual prescribed indices.
The signed family has at most six distinct exponents without a cutoff;
every fixed finite cardinality is also covered above one uniform cutoff.
-/

namespace BinomialPowerSums.Coincident.MixedTowerVariable

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits SignedPrescribed
open OddInvariantTower PrescribedMixed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ
local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ ↦ rfl

private theorem independent_sum_left_replace {K A ι κ : Type*}
    [CommRing K] [CommRing A] [Algebra K A]
    {x y : ι → A} (v : κ → A) (hxy : ∀ i,x i=y i)
    (h : AlgebraicIndependent K (Sum.elim x v)) :
    AlgebraicIndependent K (Sum.elim y v) := by
  have he : x=y := funext hxy
  rw [← he]
  exact h

private theorem actual_signed_row (r k : ℕ) (hr : 1 ≤ r) :
    rationalLift (HalfBlocks.row (r-1) k)=series (alternatingCompanion r k) := by
  change (liftQ (mk (alternatingCompanion (r-1+1) k)) : L)=_
  rw [Nat.sub_add_cancel hr]
  exact lift_mk (alternatingCompanion r k)

/-- The full repeated ordinary tower, represented by rational series. -/
abbrev ordinaryFamily (b : ℕ) (P Q : ℕ → ℕ) : OrdinaryIndex → L :=
  fun i ↦ rationalLift (ordinaryRational b P Q i)

/-- Signed normalized quotients remain jointly independent with the
entire ordinary tower whenever their actual differences are independent. -/
theorem reduced_joint_from_differences {ι : Type*} [Finite ι]
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (s : ℕ) (t : ι → ℕ)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (parameters s t i)))
        (ordinaryFamily b P Q)) := by
  let w := ordinaryRational b P Q
  have h := ordinary_tower_joint_invariants
    (differences s t) (differences_law s t) (differences_zero s t)
    hlin b hb P Q hpq
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (differences s t i))
        (fun i ↦ rationalLift (w i))) := by
    convert h.comp (Equiv.sumComm ι OrdinaryIndex)
      (Equiv.sumComm ι OrdinaryIndex).injective using 1
    funext z
    cases z <;> rfl
  have hdiff := SeedInvariantScalars.independent_of_joint w hswap
  have hred := relative_reduced_family w
    (ordinaryRational_half_supported b P Q) s t hdiff
  have hOrd : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (w i)) :=
    h.comp Sum.inl Sum.inl_injective
  have hm : Set.range (fun i ↦ rationalLift (w i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
  exact hOrd.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hred

/-- Relative variable-index signed recovery retains the entire ordinary
tower, including its repeated exponents. -/
theorem joint_from_differences {ι : Type*} [Finite ι]
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (s : ℕ) (t : ι → ℕ) (j : Option ι → ℕ)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (parameters s t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (parameters s t i) (j i)))
        (ordinaryFamily b P Q)) := by
  apply variable_companions_joint_invariants (parameters s t) j
    (by rintro (_|i); exact hs; exact ht i) hj hjs (ordinaryRational b P Q) ?_
    (reduced_joint_from_differences b hb P Q hpq s t hlin)
  intro k hk i
  cases i <;> exact CrossConstants.ordinary_weighted_half_constant _ _ k hk

/-- An actual finite signed quotient certificate suffices for variable
indices jointly with all repeated ordinary blocks. -/
theorem joint_of_reduced {n : ℕ}
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (s j : Fin n → ℕ) (hs : ∀ i,2 ≤ s i)
    (hj : ∀ i,0 < j i) (hjs : ∀ i,j i < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
        (ordinaryFamily b P Q)) := by
  classical
  cases n with
  | zero =>
    let v : Empty → ℚ⟦X⟧ := fun i ↦ nomatch i
    have h := ordinary_tower_joint_invariants v (fun i ↦ nomatch i)
      (fun i ↦ nomatch i) linearIndependent_empty_type b hb P Q hpq
    have ho := h.comp Sum.inl Sum.inl_injective
    convert ho.comp (Equiv.emptySum (Fin 0) OrdinaryIndex)
      (Equiv.emptySum (Fin 0) OrdinaryIndex).injective using 1
    funext z
    cases z with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  | succ n =>
    let jo : Option (Fin n) → ℕ := fun o ↦ o.elim (j 0) (fun i ↦ j i.succ)
    have h := joint_from_differences b hb P Q hpq (s 0)
      (fun i : Fin n ↦ s i.succ) jo (hs 0) (fun i ↦ hs i.succ)
      (by rintro (_|i); exact hj 0; exact hj i.succ)
      (by rintro (_|i); exact hjs 0; exact hjs i.succ)
      (differences_of_reduced_independence s hlin)
    let e := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl OrdinaryIndex)
    convert h.comp e e.injective using 1
    funext z
    cases z with
    | inl i => refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
    | inr i => rfl

/-- The actual-exponent form of variable-index recovery. The conversion
acts on the signed values before the independent families are joined. -/
theorem actual_joint_of_reduced {n : ℕ}
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (e j : Fin n → ℕ) (he : ∀ i,3 ≤ e i)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily b P Q)) := by
  have h := joint_of_reduced b hb P Q hpq (fun i ↦ e i-1) j
    (fun i ↦ by have := he i; omega) hj
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := he i; omega : 1 ≤ e i)] using hje i)
    hlin
  apply independent_sum_left_replace (ordinaryFamily b P Q) ?_ h
  intro i
  exact actual_signed_row (e i) (j i) (by have := he i; omega)

/-- Up to six distinct signed exponents at independently prescribed
positive admissible indices coexist with the full repeated ordinary tower.
The ordinary and signed exponent sets need not be disjoint. -/
theorem at_most_six {n : ℕ} (hn : n ≤ 6)
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily b P Q)) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hj i; have := hje i; omega
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hmin i
    have hk := hmin k
    change e i-1=e k-1 at hik
    omega
  exact actual_joint_of_reduced b hb P Q hpq e j
    (fun i ↦ by have := hmin i; omega) hj hje
    (reduced_at_most_six hn (fun i ↦ e i-1) hei (fun i ↦ by have := hmin i; omega))

/-- One signed cutoff depends only on its finite cardinality. It is
uniform over the whole repeated ordinary tower, its base index, and every
individually chosen signed companion index. -/
theorem uniform (n : ℕ) :
    ∃ N : ℕ,∀ b : ℕ,0 < b → ∀ P Q : ℕ → ℕ,(∀ i,P i < Q i) →
      ∀ e j : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
        (∀ i,0 < j i) → (∀ i,j i < e i/2) →
          AlgebraicIndependent (field seeds)
            (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
              (ordinaryFamily b P Q)) := by
  obtain ⟨N,hN⟩ := uniform_differences n 3
  refine ⟨max (N+1) 4,?_⟩
  intro b hb P Q hpq e j he hE hj hje
  have hmin (i : Fin n) : 4 ≤ e i := (le_max_right _ _).trans (hE i)
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hmin i
    have hk := hmin k
    change e i-1=e k-1 at hik
    omega
  have hlin := MixedVariable.reduced_linear_of_differences 3 (fun i ↦ e i-1)
    (hN (fun i ↦ e i-1) hei (fun i ↦ by have := hE i; omega))
  exact actual_joint_of_reduced b hb P Q hpq e j
    (fun i ↦ by have := hmin i; omega) hj hje hlin

/-- Every seed value may be retained with the full exact mixed tower
over the original rational function field. -/
theorem at_most_six_with_seeds {n : ℕ} (hn : n ≤ 6)
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily b P Q))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (at_most_six hn b hb P Q hpq e j he hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.MixedTowerVariable
