import BinomialPowerSums.CompanionBlocksInfinite
import BinomialPowerSums.MixedTowerVariableIndices

/-!
# Two full ordinary blocks with independently prescribed signed rows

The odd harmonic differences survive every ordinary stage, including
the second Leibniz direction used for the pair correction. The signed
recovery can therefore proceed over both infinite blocks and all the
individually assigned ordinary companions.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Mixed

variable {σ : Type*}

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits SignedPrescribed
open PrescribedMixed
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

private theorem supported (p q : ℕ) (r d : σ → ℕ) (i : (ℕ × Bool) ⊕ σ) :
    Supported HalfBlocks.m 0 (rationalLift (rational p q r d i)) := by
  rcases i with ⟨n,b⟩ | i
  · cases b <;> exact CrossConstants.ordinary_supported_half _ _
  · exact CrossConstants.ordinary_supported_half _ _

/-- Signed normalized quotients remain jointly independent with the
entire ordinary tower whenever their actual differences are independent. -/
theorem reduced_joint_from_differences {ι : Type*} [Finite ι]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (s : ℕ) (t : ι → ℕ)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (parameters s t i)))
        (ordinaryFamily p q r d)) := by
  rw [ordinaryFamily_eq p q hp hpq r d hr]
  let w := rational p q r d
  have h := joint_odd p q hp hpq r d hr hinj hne hd
    (differences s t) (differences_law s t) (differences_zero s t) hlin
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (differences s t i))
        (fun i ↦ rationalLift (w i))) := by
    convert h.comp (Equiv.sumComm ι ((ℕ × Bool) ⊕ σ))
      (Equiv.sumComm ι ((ℕ × Bool) ⊕ σ)).injective using 1
    funext z
    cases z <;> rfl
  have hdiff := SeedInvariantScalars.independent_of_joint w hswap
  have hred := relative_reduced_family w
    (supported p q r d) s t hdiff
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
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (s : ℕ) (t : ι → ℕ) (j : Option ι → ℕ)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (parameters s t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (parameters s t i) (j i)))
        (ordinaryFamily p q r d)) := by
  have h := reduced_joint_from_differences p q hp hpq r d hr hinj hne hd s t hlin
  rw [ordinaryFamily_eq p q hp hpq r d hr] at h ⊢
  apply variable_companions_joint_invariants (parameters s t) j
    (by rintro (_|i); exact hs; exact ht i) hj hjs (rational p q r d) ?_
    h
  intro k hk i
  rcases i with ⟨n,b⟩ | i
  · cases b <;> exact CrossConstants.ordinary_weighted_half_constant _ _ k hk
  · exact CrossConstants.ordinary_weighted_half_constant _ _ k hk

/-- An actual finite signed quotient certificate suffices for variable
indices jointly with all repeated ordinary blocks. -/
theorem joint_of_reduced {n : ℕ}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (s j : Fin n → ℕ) (hs : ∀ i,2 ≤ s i)
    (hj : ∀ i,0 < j i) (hjs : ∀ i,j i < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
        (ordinaryFamily p q r d)) := by
  classical
  cases n with
  | zero =>
    have ho := two_blocks p q hp hpq r d hr hinj hne hd
    convert ho.comp (Equiv.emptySum (Fin 0) ((ℕ × Bool) ⊕ σ))
      (Equiv.emptySum (Fin 0) ((ℕ × Bool) ⊕ σ)).injective using 1
    funext z
    cases z with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  | succ n =>
    let jo : Option (Fin n) → ℕ := fun o ↦ o.elim (j 0) (fun i ↦ j i.succ)
    have h := joint_from_differences p q hp hpq r d hr hinj hne hd (s 0)
      (fun i : Fin n ↦ s i.succ) jo (hs 0) (fun i ↦ hs i.succ)
      (by rintro (_|i); exact hj 0; exact hj i.succ)
      (by rintro (_|i); exact hjs 0; exact hjs i.succ)
      (differences_of_reduced_independence s hlin)
    let e := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl ((ℕ × Bool) ⊕ σ))
    convert h.comp e e.injective using 1
    funext z
    cases z with
    | inl i => refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
    | inr i => rfl

/-- The actual-exponent form of variable-index recovery. The conversion
acts on the signed values before the independent families are joined. -/
theorem actual_joint_of_reduced {n : ℕ}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : ∀ i,3 ≤ e i)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)) := by
  have h := joint_of_reduced p q hp hpq r d hr hinj hne hd (fun i ↦ e i-1) j
    (fun i ↦ by have := he i; omega) hj
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := he i; omega : 1 ≤ e i)] using hje i)
    hlin
  apply independent_sum_left_replace (ordinaryFamily p q r d) ?_ h
  intro i
  exact actual_signed_row (e i) (j i) (by have := he i; omega)

/-- Up to six distinct signed exponents at independently prescribed
positive admissible indices coexist with the full two-block ordinary family.
The ordinary and signed exponent sets need not be disjoint. -/
theorem at_most_six {n : ℕ} (hn : n ≤ 6)
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hj i; have := hje i; omega
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hmin i
    have hk := hmin k
    change e i-1=e k-1 at hik
    omega
  exact actual_joint_of_reduced p q hp hpq r d hr hinj hne hd e j
    (fun i ↦ by have := hmin i; omega) hj hje
    (reduced_at_most_six hn (fun i ↦ e i-1) hei (fun i ↦ by have := hmin i; omega))

/-- One signed cutoff depends only on its finite cardinality. It is
uniform over the whole two-block ordinary family, both selected exponents, and every
individually chosen signed companion index. -/
theorem uniform (n : ℕ) :
    ∃ N : ℕ,∀ p q : ℕ,3 ≤ p → p < q →
      ∀ r d : σ → ℕ,(∀ i,3 ≤ r i) → Function.Injective r →
      (∀ i,r i ≠ p ∧ r i ≠ q) → (∀ i,0 < d i) →
      ∀ e j : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
        (∀ i,0 < j i) → (∀ i,j i < e i/2) →
          AlgebraicIndependent (field seeds)
            (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
              (ordinaryFamily p q r d)) := by
  obtain ⟨N,hN⟩ := uniform_differences n 3
  refine ⟨max (N+1) 4,?_⟩
  intro p q hp hpq r d hr hinj hne hd e j he hE hj hje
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
  exact actual_joint_of_reduced p q hp hpq r d hr hinj hne hd e j
    (fun i ↦ by have := hmin i; omega) hj hje hlin

/-- Every seed value may be retained with the full exact mixed tower
over the original rational function field. -/
theorem at_most_six_with_seeds {n : ℕ} (hn : n ≤ 6)
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (at_most_six hn p q hp hpq r d hr hinj hne hd e j he hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Mixed
