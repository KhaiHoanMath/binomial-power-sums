import BinomialPowerSums.SeedLogMonomials
import BinomialPowerSums.SeedLogDerivative
import BinomialPowerSums.LucasFamilySeeds
import BinomialPowerSums.PrimeJetResidue

/-! # Adjoining first derivatives to all the seeds

Adjoin the derivatives of any selection of ordinary and alternating seeds
to the full family of seed values. Algebraic independence is equivalent
to independence of the corresponding logarithmic derivatives by themselves.
In particular every single first derivative can be included.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets PrimeJet
open scoped LaurentSeries RatFunc PowerSeries
noncomputable section

private abbrev value (f : Label) := series (f.companion f.seedIndex)
private abbrev slope (f : Label) := jet (f.companion f.seedIndex) 1

private def ratio (f : Label) : ℤ⟦X⟧ :=
  PowerSeries.invOfUnit (seed f) 1 * PowerSeries.derivative ℤ (seed f)

private theorem seed_ratio (f : Label) :
    seed f * ratio f = PowerSeries.derivative ℤ (seed f) := by
  rw [ratio, ← mul_assoc, PowerSeries.mul_invOfUnit _ _ (seed_constant f),one_mul]

private theorem value_ne (f : Label) : value f ≠ 0 := by
  rw [value, ← complexSeries_seed]
  exact ((PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff (seed f)) from by rw [seed_constant]; exact isUnit_one)).map
    complexSeries).ne_zero

private theorem slope_eq (f : Label) : slope f = laurentD (value f) := (laurentD_jet _ 0).symm

private theorem ratio_eq (f : Label) : complexSeries (ratio f) = slope f / value f := by
  have hd : complexSeries (PowerSeries.derivative ℤ (seed f)) = laurentD (complexSeries (seed f)) := by
    change emb (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.derivative ℤ (seed f))) =
      laurentD (emb (PowerSeries.map (Int.castRingHom ℂ) (seed f)))
    rw [derivative_base_change,deriv_emb]
  rw [← seed_ratio f, map_mul, complexSeries_seed] at hd
  rw [slope_eq]
  exact (eq_div_iff (value_ne f)).mpr ((mul_comm ..).trans hd)

private theorem finite_joint_iff {α β : Type} [Fintype α] [Fintype β]
    (s : α → β) (F : β → Label) (hF : Function.Injective F) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun a ↦ slope (F (s a))) (fun b ↦ value (F b))) ↔
    AlgebraicIndependent (RatFunc ℂ) (fun a ↦ slope (F (s a)) / value (F (s a))) := by
  constructor
  · intro hi
    let y := Sum.elim (fun a ↦ slope (F (s a)) / value (F (s a))) (fun b ↦ value (F b))
    have hy : AlgebraicIndependent (RatFunc ℂ) y := by
      apply independent_of_mem_adjoin hi
      let A := Algebra.adjoin (RatFunc ℂ) (Set.range y)
      have hm (i : α ⊕ β) : y i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
      rintro (a|b)
      · have h : slope (F (s a)) / value (F (s a)) * value (F (s a)) ∈ A :=
          A.mul_mem (hm (.inl a)) (hm (.inr (s a)))
        rw [div_mul_cancel₀ _ (value_ne _)] at h
        exact h
      · exact hm (.inr b)
    exact hy.comp Sum.inl Sum.inl_injective
  · intro ht
    have hf : AlgebraicIndependent (RatFunc ℂ) (fun b ↦ complexSeries (seed (F b))) := by
      simp only [complexSeries_seed]
      exact seed_family_independent hF
    have hg (a) : RelativeDigits (seed (F (s a)) * ratio (F (s a))) (seed (F (s a))) 1 := by
      rw [seed_ratio]
      exact (seed_digits _).derivative_relative
    have hr : AlgebraicIndependent (RatFunc ℂ) (fun a ↦ complexSeries (ratio (F (s a)))) := by
      simp only [ratio_eq]
      exact ht
    have h := joint_of_ratios s (fun b ↦ seed (F b)) (fun a ↦ ratio (F (s a)))
      (fun b ↦ seed_constant _) (fun b ↦ seed_digits _) hf hg hr
    convert! h using 1
    funext i
    rcases i with a | b
    · simp only [Sum.elim_inl,map_mul,ratio_eq,complexSeries_seed]
      change slope (F (s a)) = value (F (s a)) * (slope (F (s a)) / value (F (s a)))
      exact (mul_div_cancel₀ _ (value_ne _)).symm
    · exact (complexSeries_seed _).symm

private theorem sum_restrict {α β : Type}
    {x : α → LaurentSeries ℂ} {y : β → LaurentSeries ℂ}
    (h : AlgebraicIndependent (RatFunc ℂ) (Sum.elim x y)) (A : Set α) (B : Set β) :
    AlgebraicIndependent (RatFunc ℂ) (Sum.elim (fun i : A ↦ x i.val) (fun j : B ↦ y j.val)) := by
  let e : A ⊕ B → α ⊕ β := Sum.map Subtype.val Subtype.val
  have he : Function.Injective e := by
    rintro (a|a) (b|b) <;> simp [e] <;> exact Subtype.ext
  convert! h.comp e he using 1
  funext i
  cases i <;> rfl

/-- For any selection of seed derivatives, adjoining them to the family
of all seed values is equivalent to independence of their logarithmic
derivatives over the rational functions alone. -/
theorem seeds_with_derivatives_iff {ι : Type} (s : ι → Label) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun a ↦ jet ((s a).companion (s a).seedIndex) 1)
        (fun b : Label ↦ series (b.companion b.seedIndex))) ↔
    AlgebraicIndependent (RatFunc ℂ)
      (fun a ↦ jet ((s a).companion (s a).seedIndex) 1 /
        series ((s a).companion (s a).seedIndex)) := by
  constructor
  · intro h
    apply algebraicIndependent_of_finite_type
    intro A hA
    let B := s '' A
    let := hA.fintype
    let := (hA.image s).fintype
    let r (a : A) : B := ⟨s a.val,Set.mem_image_of_mem _ a.property⟩
    exact (finite_joint_iff r (fun b : B ↦ b.val) Subtype.val_injective).mp (sum_restrict h A B)
  · intro h
    apply algebraicIndependent_of_finite_type
    intro S hS
    let A : Set ι := Sum.inl ⁻¹' S
    let B : Set Label := (Sum.inr ⁻¹' S) ∪ s '' A
    have hA : A.Finite := hS.preimage Sum.inl_injective.injOn
    have hB : B.Finite := (hS.preimage Sum.inr_injective.injOn).union (hA.image s)
    let := hA.fintype
    let := hB.fintype
    let r (a : A) : B := ⟨s a.val,Or.inr (Set.mem_image_of_mem _ a.property)⟩
    have hp := (finite_joint_iff r (fun b : B ↦ b.val) Subtype.val_injective).mpr
      (h.comp (fun a : A ↦ a.val) Subtype.val_injective)
    let e : S → A ⊕ B
      | ⟨.inl a,ha⟩ => .inl ⟨a,ha⟩
      | ⟨.inr b,hb⟩ => .inr ⟨b,Or.inl hb⟩
    let d : A ⊕ B → ι ⊕ Label := Sum.map Subtype.val Subtype.val
    have hd (i : S) : d (e i) = i.val := by rcases i with ⟨a|b,_⟩ <;> rfl
    have he : Function.Injective e := by
      intro i j hij
      exact Subtype.ext ((hd i).symm.trans ((congrArg d hij).trans (hd j)))
    convert! hp.comp e he using 1
    funext i
    rcases i with ⟨a|b,_⟩ <;> rfl

/-- All seeds of both families, together with any one first derivative. -/
theorem seeds_with_one_derivative (f : Label) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun _ : Unit ↦ jet (f.companion f.seedIndex) 1)
        (fun b : Label ↦ series (b.companion b.seedIndex))) := by
  apply (seeds_with_derivatives_iff (fun _ : Unit ↦ f)).mpr
  apply algebraicIndependent_unique_type_iff.mpr
  change Transcendental (RatFunc ℂ) (slope f / value f)
  rw [slope_eq]
  exact seed_log_transcendental f

end
end BinomialPowerSums.LucasRelations
