import BinomialPowerSums.FullPrimeField

/-! # A coefficient ring contained in the differential field of the seeds

Intersecting the integral two-block ring with the inverse image of the
seed field keeps the prime-flow argument valid without adjoining its
harmonic invariants. The seed field is algebraic over this ring.
-/
namespace BinomialPowerSums.FullPrimeBlocks
open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ

def seedCoefficientRing : Subalgebra ℂ ℂ⟦X⟧ where
  carrier := {f | f ∈ baseRing ∧ (f : L) ∈ field seeds}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun hf hg ↦ ⟨add_mem hf.1 hg.1, by
    simpa only [PowerSeries.coe_add] using add_mem hf.2 hg.2⟩
  mul_mem' := fun hf hg ↦ ⟨mul_mem hf.1 hg.1, by
    simpa only [PowerSeries.coe_mul] using mul_mem hf.2 hg.2⟩
  algebraMap_mem' := fun c ↦ by
    refine ⟨baseRing.algebraMap_mem c, ?_⟩
    change ((C c : ℂ⟦X⟧) : L) ∈ field seeds
    have h := (field seeds).algebraMap_mem
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c))
    change (((Polynomial.C c : Polynomial ℂ) : RatFunc ℂ) : L) ∈ field seeds at h
    rw [← RatFunc.coe_coe, Polynomial.coe_C] at h
    exact h

theorem seedCoefficientRing_le : seedCoefficientRing ≤ baseRing := fun _ h ↦ h.1

theorem seedCoefficientRing_field {f : ℂ⟦X⟧} (hf : f ∈ seedCoefficientRing) :
    (f : L) ∈ field seeds := hf.2

instance seedLaurentAlgebra : Algebra seedCoefficientRing L :=
  ((algebraMap ℂ⟦X⟧ L).comp (algebraMap seedCoefficientRing ℂ⟦X⟧)).toAlgebra

instance seedLaurentTower : IsScalarTower seedCoefficientRing ℂ⟦X⟧ L :=
  .of_algebraMap_eq fun _ ↦ rfl

def seedFieldMap : seedCoefficientRing →+* field seeds :=
  ((algebraMap ℂ⟦X⟧ L).comp (algebraMap seedCoefficientRing ℂ⟦X⟧)).codRestrict
    (field seeds).toSubring (fun f ↦ seedCoefficientRing_field f.property)

instance seedFieldAlgebra : Algebra seedCoefficientRing (field seeds) := seedFieldMap.toAlgebra

instance seedFieldTower : IsScalarTower seedCoefficientRing (field seeds) L :=
  .of_algebraMap_eq (R := seedCoefficientRing) (S := field seeds) (A := L) fun a ↦ by
    change (a.val : L) = (seedFieldMap a).val
    rfl

theorem seedCoefficientRing_X : (X : ℂ⟦X⟧) ∈ seedCoefficientRing := by
  constructor
  · have h : (X : ℚ⟦X⟧) ∈ rationalRing window 0 := by
      apply of_integral
      intro n
      rw [coeff_X]
      split
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    simpa [liftQ] using lift_mem h
  · change ((X : ℂ⟦X⟧) : L) ∈ field seeds
    have h := (field seeds).algebraMap_mem (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)
    change (((Polynomial.X : Polynomial ℂ) : RatFunc ℂ) : L) ∈ field seeds at h
    rw [← RatFunc.coe_coe, Polynomial.coe_X] at h
    exact h

theorem seedCoefficientRing_seed {y : L} (hy : y ∈ seeds) :
    ∃ f ∈ seedCoefficientRing, (f : L) = y := by
  obtain ⟨f,hf,he⟩ := SharedPrime.seeds_uniform window 0 y hy
  refine ⟨liftQ f, ⟨lift_mem hf, ?_⟩, he⟩
  change (liftQ f : L) ∈ field seeds
  rw [he]
  exact IntermediateField.subset_adjoin _ _ hy

theorem seedCoefficientRing_polynomial (p : Polynomial ℂ) :
    (p : ℂ⟦X⟧) ∈ seedCoefficientRing := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
    exact mul_mem (seedCoefficientRing.algebraMap_mem a) (pow_mem seedCoefficientRing_X n)

theorem seed_field_algebraic {y : L} (hy : y ∈ field seeds) :
    IsAlgebraic seedCoefficientRing y := by
  have hm (f : ℂ⟦X⟧) (hf : f ∈ seedCoefficientRing) :
      IsAlgebraic seedCoefficientRing (f : L) :=
    isAlgebraic_algebraMap (A := L) (⟨f,hf⟩ : seedCoefficientRing)
  have hp (p : Polynomial ℂ) :
      IsAlgebraic seedCoefficientRing
        (algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)) := by
    change IsAlgebraic seedCoefficientRing ((p : RatFunc ℂ) : L)
    rw [← RatFunc.coe_coe]
    exact hm _ (seedCoefficientRing_polynomial p)
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := seedCoefficientRing_seed hx
    exact hm f hf
  | algebraMap a =>
    induction a using RatFunc.induction_on with
    | f p q _ =>
      rw [map_div₀, div_eq_mul_inv]
      exact (hp p).mul (hp q).inv
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

instance seedFieldIsAlgebraic : Algebra.IsAlgebraic seedCoefficientRing (field seeds) := by
  constructor
  intro x
  exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom seedCoefficientRing (field seeds) L)
    Subtype.val_injective).mp (seed_field_algebraic x.property)

theorem independent_over_seed_field {ι : Type*} {x : ι → L}
    (hx : AlgebraicIndependent seedCoefficientRing x) :
    AlgebraicIndependent (field seeds) x := hx.extendScalars _

theorem independent_over_seed_ring {ι : Type*} {x : ι → L}
    (hx : AlgebraicIndependent (field seeds) x) :
    AlgebraicIndependent seedCoefficientRing x :=
  hx.restrictScalars (fun a b h ↦ by
    apply Subtype.ext
    exact (IsFractionRing.injective ℂ⟦X⟧ L) (congrArg Subtype.val h))

end
end BinomialPowerSums.FullPrimeBlocks
