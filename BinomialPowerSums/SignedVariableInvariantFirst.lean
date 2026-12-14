import BinomialPowerSums.SignedPrescribedFirstStage

/-! # The first signed operation with additional invariants

Parabolic recovery preserves a finite independent family fixed by the
operation.  In particular, every ordinary companion can remain in the
coefficient family while first signed companions are recovered.
-/


namespace BinomialPowerSums.GradedPrimeFlow
open PowerSeries PrimeJet FullPrimeBlocks PartialPrimeFlow
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
local notation "L" => LaurentSeries ℂ

/-- Parabolic recovery while retaining all independent invariants. -/
theorem parabolic_replace {ι κ : Type*} (D : Operation)
    (hD : D.Silent seedCoefficientRing)
    (x a : ℚ⟦X⟧) (y b : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧)
    (hx : D.graph x a) (ha : D.graph a 2) (h₁ : D.graph 1 0)
    (hy : ∀ i,D.graph (y i) (b i)) (hb : ∀ i,D.graph (b i) 0)
    (hv : ∀ i,D.graph (v i) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ (liftQ (b i) : L)) (fun i ↦ (liftQ (v i) : L)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : Option ι ↦ (liftQ (i.elim x y) : L))
        (fun i ↦ (liftQ (v i) : L))) := by
  have hbE := SeedInvariantScalars.independent_of_joint v hi
  have hbP : AlgebraicIndependent (SeedInvariantScalars.coefficientRing v)
      (fun i ↦ liftQ (b i)) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing v) ℂ⟦X⟧ L)
    exact SeedInvariantScalars.independent_over_ring v hbE
  have hxP := D.parabolic_independent (SeedInvariantScalars.coefficientRing v)
    (SeedInvariantScalars.silent v D hD hv) x a y b hx ha h₁ hy hb hbP
  have hxL := hxP.map' (f:=IsScalarTower.toAlgHom
    (SeedInvariantScalars.coefficientRing v) ℂ⟦X⟧ L)
    (IsFractionRing.injective ℂ⟦X⟧ L)
  have hxE : AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i : Option ι ↦ (liftQ (i.elim x y) : L)) := by
    apply SeedInvariantScalars.independent_over_field v
    convert hxL using 1
    funext o
    cases o <;> rfl
  have hvE := hi.comp Sum.inr Sum.inr_injective
  have hm : Set.range (fun i ↦ (liftQ (v i) : L)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField v) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem v i⟩,rfl⟩
  exact hvE.sumElim_of_tower (S:=SeedInvariantScalars.extendedField v) hm hxE

end
end BinomialPowerSums.GradedPrimeFlow

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets HarmonicDigits SignedHarmonicDigits
open WeightedHalfPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

private theorem reduced_first_two (s : ℕ) : First 1 (halfReduced s) 2 := by
  have h := First.of_half (half_reduced_first s)
  rw [show (C (2:ℚ) : ℚ⟦X⟧)=2 by norm_cast] at h
  exact h

private theorem first_one_zero : First 1 1 0 := by
  simpa using First.rational_constant (by decide : 0 < 1) 1

/-- Taking all differences from one coordinate retains an independently
adjoined invariant family. -/
theorem independent_differences_joint {ι κ : Type*} [Finite ι] [Finite κ]
    (a : L) (y : ι → L) (v : κ → L)
    (h : AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim a y) v)) :
    AlgebraicIndependent E (Sum.elim (fun i ↦ y i-a) v) := by
  have h' : AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim a (fun i ↦ y i-a)) v) := by
    apply independent_of_mem_adjoin h
    let A := Algebra.adjoin E
      (Set.range (Sum.elim (fun o : Option ι ↦ o.elim a (fun i ↦ y i-a)) v))
    have hm (z : Option ι ⊕ κ) :
        Sum.elim (fun o : Option ι ↦ o.elim a (fun i ↦ y i-a)) v z ∈ A :=
      Algebra.subset_adjoin (Set.mem_range_self z)
    rintro ((_ | i) | k)
    · exact hm (.inl none)
    · change y i ∈ A
      have hh := A.add_mem (hm (.inl (some i))) (hm (.inl none))
      simpa only [Sum.elim_inl,Option.elim_some,Option.elim_none,sub_add_cancel] using hh
    · exact hm (.inr k)
  let q : ι ⊕ κ → Option ι ⊕ κ := Sum.map some id
  have hq : Function.Injective q :=
    Sum.map_injective.mpr ⟨Option.some_injective _,Function.injective_id⟩
  convert h'.comp q hq using 1
  funext z
  cases z <;> rfl

private theorem independent_family_eq {K A α : Type*}
    [CommRing K] [CommRing A] [Algebra K A] {f g : α → A}
    (hfg : f=g) (hf : AlgebraicIndependent K f) : AlgebraicIndependent K g := by
  cases hfg
  exact hf

private theorem option_subtype_independence_iff {K A ι κ : Type*}
    [CommRing K] [CommRing A] [Algebra K A]
    (a : ι) (f : ι → A) (v : κ → A) :
    AlgebraicIndependent K (Sum.elim f v) ↔
      AlgebraicIndependent K
        (Sum.elim (fun o : Option {i : ι // i≠a} ↦
          o.elim (f a) (fun i ↦ f i.val)) v) := by
  classical
  let e := Equiv.sumCongr (Equiv.optionSubtypeNe a) (Equiv.refl κ)
  have hfun : (Sum.elim (fun o : Option {i : ι // i≠a} ↦
      o.elim (f a) (fun i ↦ f i.val)) v) = (Sum.elim f v) ∘ e := by
    funext z
    rcases z with (_|i)|k <;> rfl
  rw [hfun]
  exact (algebraicIndependent_equiv e).symm

/-- Perform the empty/nonempty case split before substituting concrete
series, so the reindexing proof remains independent of their definitions. -/
private theorem recover_from_option {K A ι κ : Type*}
    [CommRing K] [CommRing A] [Algebra K A]
    (f g : ι → A) (v : κ → A)
    (hstep : ∀ a : ι,
      AlgebraicIndependent K (Sum.elim
        (fun o : Option {i : ι // i≠a} ↦ o.elim (f a) (fun i ↦ f i.val)) v) →
      AlgebraicIndependent K (Sum.elim
        (fun o : Option {i : ι // i≠a} ↦ o.elim (g a) (fun i ↦ g i.val)) v))
    (h : AlgebraicIndependent K (Sum.elim f v)) :
    AlgebraicIndependent K (Sum.elim g v) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    let : IsEmpty ι := he
    apply independent_family_eq (hf:=h)
    funext z
    cases z with
    | inl i => exact isEmptyElim i
    | inr k => rfl
  | inr he =>
    let a : ι := Classical.choice he
    exact (option_subtype_independence_iff a g v).mpr
      (hstep a ((option_subtype_independence_iff a f v).mp h))

private theorem restore_differences {K A ι κ : Type*}
    [Field K] [Field A] [Algebra K A] [Finite ι] [Finite κ]
    (a : A) (y : ι → A) (v : κ → A)
    (h : AlgebraicIndependent K
      (Sum.elim (fun o : Option ι ↦ o.elim a (fun i ↦ y i-a)) v)) :
    AlgebraicIndependent K (Sum.elim (fun o : Option ι ↦ o.elim a y) v) := by
  apply independent_of_mem_adjoin h
  let W := Algebra.adjoin K
    (Set.range (Sum.elim (fun o : Option ι ↦ o.elim a y) v))
  have hm (z : Option ι ⊕ κ) :
      Sum.elim (fun o : Option ι ↦ o.elim a y) v z ∈ W :=
    Algebra.subset_adjoin (Set.mem_range_self z)
  rintro ((_ | i) | k)
  · exact hm (.inl none)
  · exact W.sub_mem (hm (.inl (some i))) (hm (.inl none))
  · exact hm (.inr k)

private theorem first_parabolic_replace {ι κ : Type*}
    (x a : ℚ⟦X⟧) (y b : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧)
    (hx : First 1 x a) (ha : First 1 a 2)
    (hy : ∀ i,First 1 (y i) (b i)) (hb : ∀ i,First 1 (b i) 0)
    (hv : ∀ i,First 1 (v i) 0)
    (hi : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (b i)) (fun i ↦ rationalLift (v i)))) :
    AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift x)
        (fun i ↦ rationalLift (y i))) (fun i ↦ rationalLift (v i))) := by
  have hi' : AlgebraicIndependent E
      (Sum.elim (fun i ↦ (liftQ (b i) : L)) (fun i ↦ (liftQ (v i) : L))) := by
    apply independent_family_eq (hf:=hi)
    funext z
    cases z with
    | inl i => exact rationalLift_apply (b i)
    | inr i => exact rationalLift_apply (v i)
  have hp := GradedPrimeFlow.parabolic_replace
    (halfOperation 1 (by decide)) (halfOperation_silent 1 (by decide))
    x a y b v hx ha first_one_zero hy hb hv hi'
  apply independent_family_eq (hf:=hp)
  funext z
  rcases z with (_|i)|i
  · exact (rationalLift_apply x).symm
  · exact (rationalLift_apply (y i)).symm
  · exact (rationalLift_apply (v i)).symm

private theorem first_coordinates_option_joint {ι κ : Type*} [Finite ι] [Finite κ]
    (s : ℕ) (t : ι → ℕ) (hs : 3 ≤ s) (ht : ∀ i,3 ≤ t i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,First 1 (v i) 0)
    (hb : AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift (halfReduced s))
        (fun i ↦ rationalLift (halfReduced (t i))))
        (fun k ↦ rationalLift (v k)))) :
    AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift (coordinate s 1))
        (fun i ↦ rationalLift (coordinate (t i) 1)))
        (fun k ↦ rationalLift (v k))) := by
  have hd : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (halfReduced (t i)-halfReduced s))
        (fun k ↦ rationalLift (v k))) := by
    simpa only [map_sub] using independent_differences_joint _ _ _ hb
  have hx : First 1 (coordinate s 1) (halfReduced s) :=
    coordinate_first s 1 (by omega) (by decide) (by omega)
  have hy (i : ι) : First 1 (coordinate (t i) 1) (halfReduced (t i)) :=
    coordinate_first (t i) 1 (by have := ht i; omega) (by decide)
      (by have := ht i; omega)
  have hp := first_parabolic_replace
    (coordinate s 1) (halfReduced s)
    (fun i ↦ coordinate (t i) 1-coordinate s 1)
    (fun i ↦ halfReduced (t i)-halfReduced s) v
    hx (reduced_first_two s)
    (fun i ↦ (hy i).sub hx)
    (fun i ↦ by
      simpa only [sub_self] using
        ((reduced_first_two (t i)).sub (reduced_first_two s))) hv hd
  apply restore_differences
  apply independent_family_eq (hf:=hp)
  funext z
  rcases z with (_|i)|k
  · rfl
  · change rationalLift (coordinate (t i) 1-coordinate s 1)=_
    exact map_sub rationalLift _ _
  · rfl

/-- Recover all first signed coordinates while retaining a finite
family fixed by the first half-prime operation. -/
theorem first_coordinates_joint {ι κ : Type*} [Finite ι] [Finite κ]
    (s : ι → ℕ) (hs : ∀ i,3 ≤ s i) (v : κ → ℚ⟦X⟧)
    (hv : ∀ i,First 1 (v i) 0)
    (hb : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (halfReduced (s i)))
        (fun k ↦ rationalLift (v k)))) :
    AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (coordinate (s i) 1))
        (fun k ↦ rationalLift (v k))) := by
  apply recover_from_option (fun i ↦ rationalLift (halfReduced (s i)))
    (fun i ↦ rationalLift (coordinate (s i) 1)) (fun k ↦ rationalLift (v k)) ?_ hb
  intro a hr
  exact first_coordinates_option_joint (s a) (fun i : {i : ι // i≠a} ↦ s i.val)
    (hs a) (fun i ↦ hs i.val) v hv hr

/-- Recover first coordinates and future velocities while all additional
invariants remain available. -/
theorem first_replace_future_joint {ι κ ν : Type*} [Finite ι] [Finite κ] [Finite ν]
    (x y : ι → ℚ⟦X⟧) (a : ℚ⟦X⟧) (v : κ → ℚ⟦X⟧) (u : ν → ℚ⟦X⟧)
    (hx : ∀ i,First 1 (x i) (y i))
    (hy : ∀ i,First 1 (y i) 2) (ha : First 1 a 2)
    (hv : ∀ i,First 1 (v i) 2) (hu : ∀ i,First 1 (u i) 0)
    (hi : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (y i-a))
        (Sum.elim (fun i ↦ rationalLift (v i-a)) (fun i ↦ rationalLift (u i))))) :
    AlgebraicIndependent E
      (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift a)
        (fun i ↦ rationalLift (x i)))
        (Sum.elim (fun i ↦ rationalLift (v i)) (fun i ↦ rationalLift (u i)))) := by
  let b := fun i ↦ y i-a
  let w : κ ⊕ ν → ℚ⟦X⟧ := Sum.elim (fun i ↦ v i-a) u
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
  have hw0 : ∀ k,First 1 (w k) 0 := by
    rintro (i|i)
    · change First 1 (v i-a) 0
      simpa only [sub_self] using (hv i).sub ha
    · exact hu i
  have hz (i : ι) : First 1 (z i) (b i) := (hx i).sub hq
  have hstart : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (b i)) (fun i ↦ rationalLift (w i))) := by
    convert hi using 1
    funext z
    rcases z with i|(i|i) <;> rfl
  have hp := first_parabolic_replace q a z b w hq ha hz hb0 hw0 hstart
  apply independent_of_mem_adjoin hp
  let A := Algebra.adjoin E
    (Set.range (Sum.elim (fun o : Option ι ↦ o.elim (rationalLift a)
      (fun i ↦ rationalLift (x i)))
      (Sum.elim (fun i ↦ rationalLift (v i)) (fun i ↦ rationalLift (u i)))))
  have hm (k : Option ι ⊕ (κ ⊕ ν)) :
      Sum.elim (fun o : Option ι ↦ o.elim (rationalLift a)
        (fun i ↦ rationalLift (x i)))
        (Sum.elim (fun i ↦ rationalLift (v i)) (fun i ↦ rationalLift (u i))) k ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self k)
  have hqmem : rationalLift q ∈ A := by
    change rationalLift (C (1/4:ℚ)*(a*a)) ∈ A
    rw [map_mul,map_mul,rationalLift_C]
    apply A.mul_mem
    · have h := A.algebraMap_mem ((1/4:ℚ) : E)
      simpa only [map_ratCast] using h
    · exact A.mul_mem (hm (.inl none)) (hm (.inl none))
  rintro ((_ | i) | (k|k))
  · exact hqmem
  · change rationalLift (x i-q) ∈ A
    rw [map_sub]
    exact A.sub_mem (hm (.inl (some i))) hqmem
  · change rationalLift (v k-a) ∈ A
    rw [map_sub]
    exact A.sub_mem (hm (.inr (.inl k))) (hm (.inl none))
  · exact hm (.inr (.inr k))

/-- A nonempty future family supplies the reference for a first-index
step.  The additional invariants are unchanged throughout the step. -/
theorem first_replace_mixed_joint {ι κ ν : Type*} [Finite ι] [Finite κ] [Finite ν]
    [Nonempty κ] (x y : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧) (u : ν → ℚ⟦X⟧)
    (hx : ∀ i,First 1 (x i) (y i))
    (hy : ∀ i,First 1 (y i) 2) (hv : ∀ i,First 1 (v i) 2)
    (hu : ∀ i,First 1 (u i) 0)
    (hi : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (y i))
        (Sum.elim (fun i ↦ rationalLift (v i)) (fun i ↦ rationalLift (u i))))) :
    AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (x i))
        (Sum.elim (fun i ↦ rationalLift (v i)) (fun i ↦ rationalLift (u i)))) := by
  classical
  let a : κ := Classical.choice inferInstance
  let τ := {i : κ // i≠a}
  let q : Option (ι ⊕ τ) ⊕ ν → ι ⊕ (κ ⊕ ν) :=
    Sum.elim (fun o ↦ o.elim (Sum.inr (Sum.inl a))
      (Sum.elim Sum.inl (fun i ↦ Sum.inr (Sum.inl i.val))))
      (fun k ↦ Sum.inr (Sum.inr k))
  let decode : ι ⊕ (κ ⊕ ν) → Option (ι ⊕ τ) ⊕ ν :=
    Sum.elim (fun i ↦ Sum.inl (some (Sum.inl i)))
      (Sum.elim (fun i ↦ if h : i=a then Sum.inl none
        else Sum.inl (some (Sum.inr ⟨i,h⟩))) Sum.inr)
  have hq : Function.Injective q := by
    apply Function.LeftInverse.injective (g:=decode)
    rintro ((_ | (i|i)) | k)
    · simp [q,decode]
    · simp [q,decode]
    · simp [q,decode,i.property]
    · rfl
  have ho : AlgebraicIndependent E
      (Sum.elim (fun o : Option (ι ⊕ τ) ↦ o.elim (rationalLift (v a))
        (Sum.elim (fun i ↦ rationalLift (y i))
          (fun i ↦ rationalLift (v i.val))))
        (fun k ↦ rationalLift (u k))) := by
    convert hi.comp q hq using 1
    funext z
    rcases z with (_|(i|i))|k <;> rfl
  have hd := independent_differences_joint _ _ _ ho
  have hstart : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (y i-v a))
        (Sum.elim (fun i : τ ↦ rationalLift (v i.val-v a))
          (fun k ↦ rationalLift (u k)))) := by
    convert hd.comp (Equiv.sumAssoc ι τ ν).symm
      (Equiv.sumAssoc ι τ ν).symm.injective using 1
    funext z
    rcases z with i|(i|k) <;> simp only [Function.comp_apply,map_sub] <;> rfl
  have hn := first_replace_future_joint x y (v a) (fun i : τ ↦ v i.val) u
    hx hy (hv a) (fun i ↦ hv i.val) hu hstart
  let g : ι ⊕ (κ ⊕ ν) → Option ι ⊕ (τ ⊕ ν) :=
    Sum.elim (fun i ↦ Sum.inl (some i))
      (Sum.elim (fun i ↦ if h : i=a then Sum.inl none
        else Sum.inr (Sum.inl ⟨i,h⟩)) (fun k ↦ Sum.inr (Sum.inr k)))
  let f : Option ι ⊕ (τ ⊕ ν) → ι ⊕ (κ ⊕ ν) :=
    Sum.elim (fun o ↦ o.elim (Sum.inr (Sum.inl a)) Sum.inl)
      (Sum.elim (fun i ↦ Sum.inr (Sum.inl i.val)) (fun k ↦ Sum.inr (Sum.inr k)))
  have hg : Function.Injective g := by
    apply Function.LeftInverse.injective (g:=f)
    rintro (i|(i|k))
    · rfl
    · by_cases h : i=a
      · subst i
        simp [f,g]
      · simp [f,g,h]
    · rfl
  convert hn.comp g hg using 1
  funext z
  rcases z with i|(i|k)
  · rfl
  · by_cases h : i=a
    · subst i
      simp [g]
    · simp [g,h]
  · rfl

end
end BinomialPowerSums.Coincident.SignedPrescribed
