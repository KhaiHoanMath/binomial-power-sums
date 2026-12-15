import BinomialPowerSums.CompanionBlocksTower

/-!
# Two full ordinary blocks and arbitrary individual companion indices

Both selected exponents contribute every positive companion. Each
other selected exponent may contribute any one positive companion, with
no restriction on the cardinality of the index type. The argument also
retains every finite independent family of odd harmonic invariants.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


def rational {ι : Type*} (p q : ℕ) (r j : ι → ℕ) :
    (ℕ × Bool) ⊕ ι → ℚ⟦X⟧ :=
  Sum.elim (fun z => pair p q z.1 z.2) (fun i => U (r i-1) (j i))

theorem over_odd {ι κ : Type*} [Finite κ]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i => rationalLift (rational p q r j i)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set ι := Sum.inr ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inr_injective.injOn
  let := ht.fintype
  let bound : (ℕ × Bool) ⊕ ι → ℕ := Sum.elim (fun z => z.1+1) j
  let N := hs.toFinset.sup bound
  have hN (x) (hx : x ∈ s) : bound x ≤ N :=
    Finset.le_sup (f:=bound) (hs.mem_toFinset.mpr hx)
  let e : s ⊕ κ → Index t κ N := Sum.elim (fun z => match z with
    | ⟨Sum.inl (n,b),hn⟩ => some (Sum.inr (⟨n,hN _ hn⟩,b))
    | ⟨Sum.inr i,hi⟩ => some (Sum.inl (Sum.inl ⟨i,hi⟩)))
    (fun a => some (Sum.inl (Sum.inr a)))
  have he : Function.Injective e := by
    let decode : Index t κ N → Option (((ℕ × Bool) ⊕ ι) ⊕ κ) :=
      Option.map (Sum.elim
        (Sum.elim (fun i => Sum.inl (Sum.inr i.val)) Sum.inr)
        (fun z => Sum.inl (Sum.inl (z.1.val,z.2))))
    let f : s ⊕ κ → ((ℕ × Bool) ⊕ ι) ⊕ κ := Sum.map Subtype.val id
    have hf : Function.Injective f :=
      Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩
    have hdecode (x : s ⊕ κ) : decode (e x)=some (f x) := by
      rcases x with ⟨⟨n,b⟩|i,hi⟩ | a <;> rfl
    intro x y h
    apply hf
    exact Option.some.inj ((hdecode x).symm.trans ((congrArg decode h).trans (hdecode y)))
  have h := stages p q hp hpq (fun i : t => r i.val) (fun i : t => j i.val)
    (fun i => hr i.val) (hinj.comp Subtype.val_injective)
    (fun i => hne i.val) (fun i => hj i.val) v hv hz hlin N
  apply SeedInvariantScalars.independent_of_joint v
  convert h.comp e he using 1
  funext z
  rcases z with ⟨⟨n,b⟩|i,hi⟩ | a
  · rfl
  · change rationalLift (U (r i-1) (j i)) =
      rationalLift (stage p q (fun i : t => r i.val) (fun i : t => j i.val) N ⟨i,hi⟩)
    rw [stage,if_pos (show j i ≤ N from hN _ hi)]
  · rfl

theorem joint_odd {ι κ : Type*} [Finite κ]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (rational p q r j i))
        (fun k => rationalLift (v k))) := by
  have hm : Set.range (fun i => rationalLift (v i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField v) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem v i⟩,rfl⟩
  exact (OddDigitLaw.independent_of_linearIndependent v hv hlin).sumElim_of_tower
    (S:=SeedInvariantScalars.extendedField v) hm
    (over_odd p q hp hpq r j hr hinj hne hj v hv hz hlin)

/-- Both reference rows at every positive index and one other row
per remaining exponent, as actual series. -/
def ordinaryFamily {ι : Type*} (p q : ℕ) (r j : ι → ℕ) : (ℕ × Bool) ⊕ ι → L :=
  Sum.elim (fun z => series (ordinaryCompanion (if z.2 then p else q) (z.1+1)))
    (fun i => series (ordinaryCompanion (r i) (j i)))

theorem ordinaryFamily_eq {ι : Type*} (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q)
    (r j : ι → ℕ) (hr : ∀ i,3 ≤ r i) :
    ordinaryFamily p q r j = fun i => rationalLift (rational p q r j i) := by
  funext z
  rcases z with ⟨n,b⟩ | i
  · cases b <;> simp [ordinaryFamily,rational,pair,U,lift_mk,
      Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.sub_add_cancel (by omega : 1 ≤ q)]
  · simp only [ordinaryFamily,rational,Sum.elim_inr,U,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)]

/-- All positive ordinary companions at two prescribed exponents and
one individually chosen companion at every other selected exponent. -/
theorem two_blocks {ι : Type*}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (field seeds) (ordinaryFamily p q r j) := by
  rw [ordinaryFamily_eq p q hp hpq r j hr]
  let v : Empty → ℚ⟦X⟧ := fun i => nomatch i
  exact (joint_odd p q hp hpq r j hr hinj hne hj v
    (fun i => nomatch i) (fun i => nomatch i) linearIndependent_empty_type).comp
    Sum.inl Sum.inl_injective

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := L) fun _ => rfl

/-- Joint independence with the values of every ordinary and signed
seed of exponent at least three over the original rational function field. -/
theorem two_blocks_and_all_seeds {ι : Type*}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (ordinaryFamily p q r j)
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _
    (two_blocks p q hp hpq r j hr hinj hne hj)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks
