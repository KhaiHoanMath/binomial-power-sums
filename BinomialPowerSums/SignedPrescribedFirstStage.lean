import BinomialPowerSums.SignedPrescribedGraded
import Mathlib.Logic.Equiv.Option

/-! # The first signed flow with unused velocities retained

The first odd prime flow has acceleration two.  Squaring one unused
velocity supplies a parabolic reference coordinate.  This permits the
first companion coordinates to be recovered while all unused velocities
are retained for the subsequent graded argument.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets HarmonicDigits SignedHarmonicDigits
open WeightedHalfPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

/-- Taking differences from one retained coordinate preserves
independence of all the differences. -/
theorem independent_differences {ι : Type*} [Finite ι]
    (a : L) (y : ι → L)
    (h : AlgebraicIndependent E (fun o : Option ι ↦ o.elim a y)) :
    AlgebraicIndependent E (fun i ↦ y i-a) := by
  have h' : AlgebraicIndependent E
      (fun o : Option ι ↦ o.elim a (fun i ↦ y i-a)) := by
    apply independent_of_mem_adjoin h
    let A := Algebra.adjoin E
      (Set.range fun o : Option ι ↦ o.elim a (fun i ↦ y i-a))
    have hm (o : Option ι) : o.elim a (fun i ↦ y i-a) ∈ A :=
      Algebra.subset_adjoin (Set.mem_range_self o)
    rintro (_|i)
    · exact hm none
    · change y i ∈ A
      have hh := A.add_mem (hm (some i)) (hm none)
      simpa only [Option.elim_some,Option.elim_none,sub_add_cancel] using hh
  exact h'.comp Option.some (Option.some_injective ι)

private theorem reduced_first_two (s : ℕ) : First 1 (halfReduced s) 2 := by
  have h := First.of_half (half_reduced_first s)
  rw [show (C (2:ℚ) : ℚ⟦X⟧)=2 by norm_cast] at h
  exact h

private theorem first_one_zero : First 1 1 0 := by
  simpa using First.rational_constant (by decide : 0 < 1) 1

/-- At the first index, independent reduced velocities recover the
same finite family of coordinates, without an auxiliary exponent. -/
theorem first_coordinates_of_reduced {ι : Type*} [Finite ι]
    (s : ι → ℕ) (hs : ∀ i,3 ≤ s i)
    (hb : AlgebraicIndependent E (fun i ↦ rationalLift (halfReduced (s i)))) :
    AlgebraicIndependent E (fun i ↦ rationalLift (coordinate (s i) 1)) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let : IsEmpty ι := h
    exact algebraicIndependent_empty_type
  | inr h =>
    let : Nonempty ι := h
    let a : ι := Classical.choice h
    let κ := {i : ι // i≠a}
    let e : Option κ ≃ ι := Equiv.optionSubtypeNe a
    have hr : AlgebraicIndependent E
        (fun o : Option κ ↦ o.elim (rationalLift (halfReduced (s a)))
          (fun i ↦ rationalLift (halfReduced (s i.val)))) := by
      convert hb.comp e e.injective using 1
      funext o
      cases o <;> rfl
    have hd := independent_differences _ _ hr
    have hbP : AlgebraicIndependent seedCoefficientRing
        (fun i : κ ↦ liftQ (halfReduced (s i.val)-halfReduced (s a))) := by
      apply AlgebraicIndependent.of_comp
        (IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ L)
      apply independent_over_seed_ring
      change AlgebraicIndependent E
        (fun i : κ ↦ rationalLift (halfReduced (s i.val)-halfReduced (s a)))
      simpa only [map_sub] using hd
    have hx (i : ι) : First 1 (coordinate (s i) 1) (halfReduced (s i)) :=
      coordinate_first (s i) 1 (by have := hs i; omega) (by decide)
        (by have := hs i; omega)
    have hp := (halfOperation 1 (by decide)).parabolic_independent
      seedCoefficientRing (halfOperation_silent 1 (by decide))
      (coordinate (s a) 1) (halfReduced (s a))
      (fun i : κ ↦ coordinate (s i.val) 1-coordinate (s a) 1)
      (fun i : κ ↦ halfReduced (s i.val)-halfReduced (s a))
      (hx a) (reduced_first_two (s a)) first_one_zero
      (fun i ↦ (hx i.val).sub (hx a))
      (fun i ↦ by
        change First 1 (halfReduced (s i.val)-halfReduced (s a)) 0
        simpa only [sub_self] using
          ((reduced_first_two (s i.val)).sub (reduced_first_two (s a)))) hbP
    have hpL := hp.map' (f:=IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ L)
      (IsFractionRing.injective ℂ⟦X⟧ L)
    have hpE := independent_over_seed_field hpL
    have ho : AlgebraicIndependent E
        (fun o : Option κ ↦ o.elim (rationalLift (coordinate (s a) 1))
          (fun i ↦ rationalLift (coordinate (s i.val) 1))) := by
      apply independent_of_mem_adjoin hpE
      let A := Algebra.adjoin E
        (Set.range fun o : Option κ ↦ o.elim (rationalLift (coordinate (s a) 1))
          (fun i ↦ rationalLift (coordinate (s i.val) 1)))
      have hm (o : Option κ) : o.elim (rationalLift (coordinate (s a) 1))
          (fun i ↦ rationalLift (coordinate (s i.val) 1)) ∈ A :=
        Algebra.subset_adjoin (Set.mem_range_self o)
      rintro (_|i)
      · exact hm none
      · change rationalLift (coordinate (s i.val) 1-coordinate (s a) 1) ∈ A
        rw [map_sub]
        exact A.sub_mem (hm (some i)) (hm none)
    apply (algebraicIndependent_equiv e).mp
    convert ho using 1
    funext o
    cases o <;> rfl

/-- A first-flow replacement retains a reference velocity and every
other future velocity.  All relevant differences are invariants. -/
theorem first_replace_with_future {ι κ : Type*} [Finite ι] [Finite κ]
    (x y : ι → ℚ⟦X⟧) (a : ℚ⟦X⟧) (v : κ → ℚ⟦X⟧)
    (hx : ∀ i,First 1 (x i) (y i))
    (hy : ∀ i,First 1 (y i) 2) (ha : First 1 a 2)
    (hv : ∀ i,First 1 (v i) 2)
    (hi : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (y i-a))
        (fun i ↦ rationalLift (v i-a)))) :
    AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift a)
        (fun i ↦ rationalLift (x i))) (fun i ↦ rationalLift (v i))) := by
  let b := fun i ↦ y i-a
  let w := fun i ↦ v i-a
  let q : ℚ⟦X⟧ := C (1/4:ℚ)*(a*a)
  let z := fun i ↦ x i-q
  have hq : First 1 q a := by
    have h := (First.rational_constant (by decide : 0 < 1) (1/4:ℚ)).mul (ha.mul ha)
    have hc : (C (1/4:ℚ) : ℚ⟦X⟧)*4=1 := by
      rw [show (4:ℚ⟦X⟧)=C (4:ℚ) by norm_cast,← map_mul]
      norm_num
    have he : (0:ℚ⟦X⟧)*(a*a)+C (1/4:ℚ)*(2*a+a*2)=a := by
      calc
        _ = (C (1/4:ℚ)*4)*a := by ring
        _ = a := by rw [hc,one_mul]
    rw [he] at h
    exact h
  have hb0 (i : ι) : First 1 (b i) 0 := by
    simpa only [sub_self] using (hy i).sub ha
  have hw0 (i : κ) : First 1 (w i) 0 := by
    simpa only [sub_self] using (hv i).sub ha
  have hz (i : ι) : First 1 (z i) (b i) := (hx i).sub hq
  have hbE := SeedInvariantScalars.independent_of_joint w hi
  have hbP : AlgebraicIndependent (SeedInvariantScalars.coefficientRing w)
      (fun i ↦ liftQ (b i)) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing w) ℂ⟦X⟧ L)
    exact SeedInvariantScalars.independent_over_ring w hbE
  have hp := (halfOperation 1 (by decide)).parabolic_independent
    (SeedInvariantScalars.coefficientRing w)
    (SeedInvariantScalars.silent w (halfOperation 1 (by decide))
      (halfOperation_silent 1 (by decide)) hw0)
    q a z b hq ha first_one_zero hz hb0 hbP
  have hpL := hp.map' (f:=IsScalarTower.toAlgHom
    (SeedInvariantScalars.coefficientRing w) ℂ⟦X⟧ L)
    (IsFractionRing.injective ℂ⟦X⟧ L)
  have hpE := SeedInvariantScalars.independent_over_field w hpL
  have hwE := hi.comp Sum.inr Sum.inr_injective
  have hm : Set.range (fun i ↦ rationalLift (w i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
  have hj := hwE.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hpE
  apply independent_of_mem_adjoin hj
  let A := Algebra.adjoin E
    (Set.range (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift a)
      (fun i ↦ rationalLift (x i))) (fun i ↦ rationalLift (v i))))
  have hmem (i : Option ι ⊕ κ) :
      Sum.elim (fun o : Option ι ↦ o.elim (rationalLift a)
        (fun i ↦ rationalLift (x i))) (fun i ↦ rationalLift (v i)) i ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  have hqmem : rationalLift q ∈ A := by
    change rationalLift (C (1/4:ℚ)*(a*a)) ∈ A
    rw [map_mul,map_mul,rationalLift_C]
    apply A.mul_mem
    · have h := A.algebraMap_mem ((1/4:ℚ) : E)
      simpa only [map_ratCast] using h
    · exact A.mul_mem (hmem (.inl none)) (hmem (.inl none))
  rintro ((_ | i) | k)
  · exact hqmem
  · change rationalLift (x i-q) ∈ A
    rw [map_sub]
    exact A.sub_mem (hmem (.inl (some i))) hqmem
  · change rationalLift (v k-a) ∈ A
    rw [map_sub]
    exact A.sub_mem (hmem (.inr k)) (hmem (.inl none))

/-- Replace any first-index subfamily while retaining a nonempty
finite family of future velocities. -/
theorem first_replace_mixed {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
    (x y : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧)
    (hx : ∀ i,First 1 (x i) (y i))
    (hy : ∀ i,First 1 (y i) 2) (hv : ∀ i,First 1 (v i) 2)
    (hi : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (y i)) (fun i ↦ rationalLift (v i)))) :
    AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (x i)) (fun i ↦ rationalLift (v i))) := by
  classical
  let a : κ := Classical.choice inferInstance
  let τ := {i : κ // i≠a}
  let e₀ : Option ι ≃ ι ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit ι
  let e₁ : τ ⊕ PUnit.{1} ≃ κ :=
    (Equiv.optionEquivSumPUnit τ).symm.trans (Equiv.optionSubtypeNe a)
  let e : Option ι ⊕ τ ≃ ι ⊕ κ :=
    (Equiv.sumCongr e₀ (Equiv.refl τ)).trans
      ((Equiv.sumAssoc ι PUnit.{1} τ).trans
        (Equiv.sumCongr (Equiv.refl ι)
          ((Equiv.sumComm PUnit.{1} τ).trans e₁)))
  have ho : AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift (v a))
        (fun i ↦ rationalLift (y i))) (fun i : τ ↦ rationalLift (v i.val))) := by
    convert hi.comp e e.injective using 1
    funext z
    rcases z with (_|i)|i <;> rfl
  have hd : AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift (v a))
        (fun i ↦ rationalLift (y i-v a)))
        (fun i : τ ↦ rationalLift (v i.val-v a))) := by
    apply independent_of_mem_adjoin ho
    let A := Algebra.adjoin E
      (Set.range (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift (v a))
        (fun i ↦ rationalLift (y i-v a)))
        (fun i : τ ↦ rationalLift (v i.val-v a))))
    have hm (z : Option ι ⊕ τ) :
        Sum.elim (fun o : Option ι ↦ o.elim (rationalLift (v a))
          (fun i ↦ rationalLift (y i-v a)))
          (fun i : τ ↦ rationalLift (v i.val-v a)) z ∈ A :=
      Algebra.subset_adjoin (Set.mem_range_self z)
    rintro ((_ | i) | k)
    · exact hm (.inl none)
    · change rationalLift (y i) ∈ A
      have h := A.add_mem (hm (.inl (some i))) (hm (.inl none))
      simpa only [Sum.elim_inl,Option.elim_some,Option.elim_none,map_sub,
        sub_add_cancel] using h
    · change rationalLift (v k.val) ∈ A
      have h := A.add_mem (hm (.inr k)) (hm (.inl none))
      simpa only [Sum.elim_inr,Sum.elim_inl,Option.elim_none,map_sub,
        sub_add_cancel] using h
  let f : ι ⊕ τ → Option ι ⊕ τ := Sum.elim (fun i ↦ .inl (some i)) Sum.inr
  have hf : Function.Injective f := by
    rintro (i|i) (k|k) h
    · simpa only [f,Sum.elim_inl,Sum.inl.injEq,Option.some.injEq] using h
    · change Sum.inl (some i)=Sum.inr k at h
      cases h
    · change Sum.inr i=Sum.inl (some k) at h
      cases h
    · simpa only [f,Sum.elim_inr,Sum.inr.injEq] using h
  have hd' : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (y i-v a))
        (fun i : τ ↦ rationalLift (v i.val-v a))) := by
    convert hd.comp f hf using 1
    funext z
    cases z <;> rfl
  have hn := first_replace_with_future x y (v a) (fun i : τ ↦ v i.val)
    hx hy (hv a) (fun i ↦ hv i.val) hd'
  apply (algebraicIndependent_equiv e).mp
  convert hn using 1
  funext z
  rcases z with (_|i)|i <;> rfl

end
end BinomialPowerSums.Coincident.SignedPrescribed
