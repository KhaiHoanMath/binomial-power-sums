import BinomialPowerSums.CompanionBlocksStage

/-!
# Changing the two ordinary reference exponents

When no additional row is scheduled at the current stage the two
exponents can be chosen freely. In a stage with additional rows,
any pair whose velocities are still available can serve as references.
These include exponents scheduled for later stages.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open PartialPrimeFlow SeedInvariantScalars
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ

/-- For a lone moving coordinate, adjoin its nonzero velocity to the
coefficient ring temporarily. It need not belong to the original ring. -/
theorem affine {ι κ : Type*} (D : Operation) (hD : D.Silent seedCoefficientRing)
    (x a : ℚ⟦X⟧) (y b : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧)
    (hx : D.graph x a) (ha : D.graph a 0)
    (hy : ∀ i,D.graph (y i) (b i)) (hb : ∀ i,D.graph (b i) 0)
    (hv : ∀ i,D.graph (v i) 0)
    (hc : Nonempty ι → liftQ a ∈ coefficientRing v) (ha₀ : a ≠ 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (b i)) (fun i => rationalLift (v i)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : Option ι => rationalLift (i.elim x y))
        (fun i => rationalLift (v i))) := by
  cases isEmpty_or_nonempty ι with
  | inr h =>
    exact GradedPrimeFlow.affine_replace D hD x a y b v hx ha hy hb hv (hc h) ha₀ hi
  | inl h =>
    let w : Option κ → ℚ⟦X⟧ := fun i => i.elim a v
    have hw (i : Option κ) : D.graph (w i) 0 := by
      cases i
      · exact ha
      · exact hv _
    have hbi : AlgebraicIndependent (coefficientRing w) (fun i => liftQ (b i)) :=
      algebraicIndependent_empty_type_iff.mpr Subtype.val_injective
    have hp := D.affine_independent (coefficientRing w) (silent w D hD hw)
      x a y b hx ha hy hb (invariant_mem w none) ha₀ hbi
    have hl := hp.map' (f:=IsScalarTower.toAlgHom (coefficientRing w) ℂ⟦X⟧ L)
      (IsFractionRing.injective ℂ⟦X⟧ L)
    have he := independent_over_field w hl
    apply (hi.comp Sum.inr Sum.inr_injective).sumElim_of_tower (S:=extendedField w) _ he
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,invariant_field_mem w (some i)⟩,rfl⟩

/-- An exponent whose velocity relative to p is available. -/
def Available {κ : Type*} (p q : ℕ) (v : κ → ℚ⟦X⟧) (a : ℕ) : Prop :=
  a=p ∨ a=q ∨ ∃ i,v i=remainder p q a

private theorem velocity_mem {κ : Type*} {p q a : ℕ} (hpq : p < q)
    (v : κ → ℚ⟦X⟧) (h : Available p q v a) :
    liftQ (velocity p a) ∈ coefficientRing (fun i : Option κ => i.elim (velocity p q) v) := by
  let w := fun i : Option κ => i.elim (velocity p q) v
  have hu : liftQ (velocity p q) ∈ coefficientRing w := invariant_mem w none
  rcases h with rfl | rfl | ⟨i,hi⟩
  · simp [velocity]
  · exact hu
  · have he := invariant_mem w (some i)
    change liftQ (v i) ∈ coefficientRing w at he
    rw [hi,remainder_eq _ _ _ hpq,map_sub,map_mul] at he
    have hc : liftQ (C (slope p q a)) ∈ coefficientRing w := by
      rw [liftQ,PowerSeries.map_C]
      exact (coefficientRing w).algebraMap_mem _
    simpa only [sub_add_cancel] using
      (coefficientRing w).add_mem he ((coefficientRing w).mul_mem hc hu)

private theorem scalar_mem (A : Subalgebra (field seeds) L) (c : ℚ) :
    rationalLift (C c) ∈ A := by
  rw [rationalLift_C]
  exact A.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem (field seeds) _⟩ : field seeds)

private theorem velocity_adjoin {κ : Type*} {p q a : ℕ} (hpq : p < q)
    (v : κ → ℚ⟦X⟧) (h : Available p q v a) (A : Subalgebra (field seeds) L)
    (hu : rationalLift (velocity p q) ∈ A) (hv : ∀ i,rationalLift (v i) ∈ A) :
    rationalLift (velocity p a) ∈ A := by
  rcases h with rfl | rfl | ⟨i,hi⟩
  · simp [velocity]
  · exact hu
  · have he := hv i
    rw [hi,remainder_eq _ _ _ hpq,map_sub,map_mul] at he
    simpa only [sub_add_cancel] using A.add_mem he (A.mul_mem (scalar_mem A (slope p q a)) hu)

private theorem velocity_diff (p a b : ℕ) :
    velocity a b=velocity p b-velocity p a := by
  simp only [velocity,sub_sub_sub_cancel_right]

/-- An ordinary stage with two freely varying references, provided the
necessary velocities have been retained whenever more rows are present. -/
theorem recover {ι κ : Type*} [Finite ι] [Finite κ]
    (p q a b j : ℕ) (hp : 3 ≤ p) (hpq : p < q)
    (ha : 3 ≤ a) (hab : a < b) (hj : 2 ≤ j)
    (r : ι → ℕ) (hr : ∀ i,3 ≤ r i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,WeightedPrimeBlocks.First (2*j-1) (v i) 0)
    (hav : Nonempty ι → Available p q v a ∧ Available p q v b)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (remainder p q (r i)))
        (fun o : Option κ => rationalLift (o.elim (velocity p q) v)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o : Option (Option ι) => rationalLift
        (o.elim (U (a-1) j) (fun l =>
          l.elim (U (b-1) j) (fun i => U (r i-1) j))))
        (fun o : Option κ => rationalLift (o.elim (velocity p q) v))) := by
  let w : Option κ → ℚ⟦X⟧ := fun o => o.elim (velocity p q) v
  have hw (o : Option κ) : WeightedPrimeBlocks.First (2*j-1) (w o) 0 := by
    cases o
    · exact (velocity_first p q hp (by omega)).raise (by omega)
    · exact hv _
  have hmem (h : Nonempty ι) : liftQ (velocity a b) ∈ coefficientRing w := by
    rw [velocity_diff p a b,map_sub]
    exact (coefficientRing w).sub_mem (velocity_mem hpq v (hav h).2) (velocity_mem hpq v (hav h).1)
  have hvel : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (velocity a (r i)))
        (fun o => rationalLift (w o))) := by
    apply independent_of_mem_adjoin hi
    let z := Sum.elim (fun i => rationalLift (velocity a (r i))) (fun o => rationalLift (w o))
    let A := Algebra.adjoin (field seeds) (Set.range z)
    have hm (i) : z i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    have hu : rationalLift (velocity p q) ∈ A := hm (Sum.inr none)
    rintro (i|o)
    · change rationalLift (remainder p q (r i)) ∈ A
      have hpa := velocity_adjoin hpq v (hav ⟨i⟩).1 A hu (fun u => hm (Sum.inr (some u)))
      have he : velocity p (r i)=velocity a (r i)+velocity p a := by
        rw [velocity_diff p a (r i),sub_add_cancel]
      rw [remainder_eq _ _ _ hpq,he,map_sub,map_add,map_mul]
      exact A.sub_mem (A.add_mem (hm (Sum.inl i)) hpa) (A.mul_mem (scalar_mem A _) hu)
    · exact hm (Sum.inr o)
  have hx := relative_first j a b (by omega) ha (by omega)
  have hy (i : ι) := relative_first j a (r i) (by omega) ha (hr i)
  have hodd := affine
    (operation (2*j-1) (by omega)) (operation_silent _ (by omega))
    (relative j a b) (velocity a b) (fun i => relative j a (r i))
    (fun i => velocity a (r i)) w hx
    ((velocity_first a b ha (by omega)).raise (by omega)) hy
    (fun i => (velocity_first a (r i) ha (hr i)).raise (by omega)) hw hmem
    (velocity_ne hab) hvel
  let z : Option ι ⊕ Option κ → ℚ⟦X⟧ :=
    Sum.elim (fun o => o.elim (relative j a b) (fun i => relative j a (r i))) w
  have hz : AlgebraicIndependent (field seeds) (fun i => rationalLift (z i)) := by
    convert hodd using 1
    funext i
    cases i <;> rfl
  have hz₀ (i) : WeightedPrimeBlocks.First (2*j) (z i) 0 := by
    rcases i with (_|i) | o
    · exact hx.raise (by omega)
    · exact (hy i).raise (by omega)
    · exact (hw o).raise (by omega)
  have heven := GradedPrimeFlow.constant_replace
    (operation (2*j) (by omega)) (operation_silent _ (by omega))
    (U (a-1) j) (C (HigherIndex.amplitude (a-1) j)*F (a-1)) z
    (row_first (a-1) j (by omega)) (row_velocity_invariant (a-1) j (2*j) (by omega)) hz₀
    (seedRing_mem z (row_velocity_mem (a-1) j (by omega)))
    (row_velocity_ne_zero (a-1) j) hz
  let E : Option (Option ι) ⊕ Option κ → Option (Option ι ⊕ Option κ) :=
    Sum.elim (fun o => o.elim none (fun i => some (Sum.inl i)))
      (fun o => some (Sum.inr o))
  have hE : Function.Injective E := by
    rintro ((_ | i) | c) ((_ | l) | d) h <;> simp [E] at h ⊢ <;> assumption
  apply independent_of_mem_adjoin (heven.comp E hE)
  let original : Option (Option ι) ⊕ Option κ → L :=
    Sum.elim (fun o => rationalLift (o.elim (U (a-1) j)
      (fun l => l.elim (U (b-1) j) (fun i => U (r i-1) j))))
      (fun o => rationalLift (w o))
  let A := Algebra.adjoin (field seeds) (Set.range original)
  have hm (i) : original i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  have hA : rationalLift (U (a-1) j) ∈ A := hm (Sum.inl none)
  rintro ((_ | (_ | i)) | o)
  · exact hA
  · exact GeneralCompanionAnchor.First.relative_coordinate_mem A j (b-1) (a-1)
      (by omega) (by omega) (hm (Sum.inl (some none))) hA
  · exact GeneralCompanionAnchor.First.relative_coordinate_mem A j (r i-1) (a-1)
      (by have := hr i; omega) (by omega) (hm (Sum.inl (some (some i)))) hA
  · exact hm (Sum.inr o)

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating
