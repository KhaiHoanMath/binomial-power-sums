import BinomialPowerSums.SeedLogAll

/-! # Normalization of arbitrary seed derivatives

Every derivative of an integral Lucas series has the same expanded
factor after reduction modulo a large prime. Consequently the Cartier
separation argument applies at every derivative order, not only to the
logarithmic derivative. Algebraic independence of any chosen higher
seed derivatives together with all seed values is equivalent to
independence of the corresponding normalized derivatives.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets PrimeJet Filter
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Differentiation preserves the expanded factor and its degree bound. -/
theorem RelativeDigits.derivative {f g : ℤ⟦X⟧} {d : ℕ}
    (h : RelativeDigits g f d) : RelativeDigits (PowerSeries.derivative ℤ g) f d := by
  filter_upwards [h] with p hp pp
  obtain ⟨A,hA,he⟩ := hp pp
  have hd := congrArg (PowerSeries.derivative (ZMod p)) he
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_expand_zero pp,
    PowerSeries.derivative_coe, mul_zero, zero_add, mul_comm] at hd
  exact ⟨A.derivative, (Polynomial.natDegree_derivative_le A).trans
    ((Nat.sub_le _ _).trans hA), (derivative_base_change _ _).trans hd⟩

/-- Every fixed higher derivative of a Lucas series has the original
series as its expanded factor. -/
theorem Digits.iterate_derivative_relative {f : ℤ⟦X⟧} (h : Digits f) (k : ℕ) :
    RelativeDigits ((PowerSeries.derivative ℤ)^[k] f) f 1 := by
  induction k with
  | zero => exact h.relative
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.derivative

/-- The normalized derivative of an integral seed is still integral. -/
def normalizedSeedJet (f : Label) (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.invOfUnit (seed f) 1 * (PowerSeries.derivative ℤ)^[k] (seed f)

theorem seed_mul_normalizedSeedJet (f : Label) (k : ℕ) :
    seed f * normalizedSeedJet f k = (PowerSeries.derivative ℤ)^[k] (seed f) := by
  rw [normalizedSeedJet, ← mul_assoc, PowerSeries.mul_invOfUnit _ _ (seed_constant f), one_mul]

private abbrev value (f : Label) := series (f.companion f.seedIndex)
private abbrev rawJet (f : Label) (k : ℕ) := jet (f.companion f.seedIndex) k

private theorem value_ne (f : Label) : value f ≠ 0 := by
  rw [value, ← complexSeries_seed]
  exact ((PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff (seed f)) from by rw [seed_constant]; exact isUnit_one)).map
    complexSeries).ne_zero

private theorem complex_derivative (u : ℤ⟦X⟧) :
    complexSeries (PowerSeries.derivative ℤ u) = laurentD (complexSeries u) := by
  change emb (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.derivative ℤ u)) =
    laurentD (emb (PowerSeries.map (Int.castRingHom ℂ) u))
  rw [derivative_base_change, deriv_emb]

theorem complex_seed_derivative (f : Label) (k : ℕ) :
    complexSeries ((PowerSeries.derivative ℤ)^[k] (seed f)) =
      jet (f.companion f.seedIndex) k := by
  induction k with
  | zero => exact complexSeries_seed f
  | succ k ih =>
    rw [Function.iterate_succ_apply', complex_derivative, ih, laurentD_jet]

/-- The integral normalization agrees with the quotient in complex
Laurent series. -/
theorem complex_normalizedSeedJet (f : Label) (k : ℕ) :
    complexSeries (normalizedSeedJet f k) =
      jet (f.companion f.seedIndex) k / series (f.companion f.seedIndex) := by
  apply (eq_div_iff (value_ne f)).mpr
  rw [mul_comm, value, ← complexSeries_seed, ← map_mul, seed_mul_normalizedSeedJet,
    complex_seed_derivative]

private theorem finite_normalized_iff {α β : Type} [Fintype α] [Fintype β]
    (s : α → β) (F : β → Label) (hF : Function.Injective F) (k : α → ℕ) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun a ↦ rawJet (F (s a)) (k a)) (fun b ↦ value (F b))) ↔
    AlgebraicIndependent (RatFunc ℂ)
      (fun a ↦ rawJet (F (s a)) (k a) / value (F (s a))) := by
  constructor
  · intro hi
    let y := Sum.elim (fun a ↦ rawJet (F (s a)) (k a) / value (F (s a))) (fun b ↦ value (F b))
    have hy : AlgebraicIndependent (RatFunc ℂ) y := by
      apply independent_of_mem_adjoin hi
      let A := Algebra.adjoin (RatFunc ℂ) (Set.range y)
      have hm (i : α ⊕ β) : y i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
      rintro (a|b)
      · have h := A.mul_mem (hm (.inl a)) (hm (.inr (s a)))
        change rawJet (F (s a)) (k a) / value (F (s a)) * value (F (s a)) ∈ A at h
        rw [div_mul_cancel₀ _ (value_ne _)] at h
        exact h
      · exact hm (.inr b)
    exact hy.comp Sum.inl Sum.inl_injective
  · intro ht
    have hf : AlgebraicIndependent (RatFunc ℂ) (fun b ↦ complexSeries (seed (F b))) := by
      simp only [complexSeries_seed]
      exact seed_family_independent hF
    have hg (a) : RelativeDigits
        (seed (F (s a)) * normalizedSeedJet (F (s a)) (k a)) (seed (F (s a))) 1 := by
      rw [seed_mul_normalizedSeedJet]
      exact (seed_digits _).iterate_derivative_relative _
    have hr : AlgebraicIndependent (RatFunc ℂ)
        (fun a ↦ complexSeries (normalizedSeedJet (F (s a)) (k a))) := by
      simp only [complex_normalizedSeedJet]
      exact ht
    have h := joint_of_ratios s (fun b ↦ seed (F b))
      (fun a ↦ normalizedSeedJet (F (s a)) (k a))
      (fun b ↦ seed_constant _) (fun b ↦ seed_digits _) hf hg hr
    convert! h using 1
    funext i
    rcases i with a | b
    · exact (congrArg complexSeries (seed_mul_normalizedSeedJet _ _)).trans
        (complex_seed_derivative _ _) |>.symm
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

/-- For any choice of labels and derivative orders, the joint
independence question reduces exactly to the normalized derivatives.
All seed values in both families can be retained at once. -/
theorem seeds_with_higher_jets_iff {ι : Type} (s : ι → Label) (k : ι → ℕ) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun a ↦ jet ((s a).companion (s a).seedIndex) (k a))
        (fun b : Label ↦ series (b.companion b.seedIndex))) ↔
    AlgebraicIndependent (RatFunc ℂ)
      (fun a ↦ jet ((s a).companion (s a).seedIndex) (k a) /
        series ((s a).companion (s a).seedIndex)) := by
  constructor
  · intro h
    apply algebraicIndependent_of_finite_type
    intro A hA
    let B := s '' A
    let := hA.fintype
    let := (hA.image s).fintype
    let r (a : A) : B := ⟨s a.val,Set.mem_image_of_mem _ a.property⟩
    exact (finite_normalized_iff r (fun b : B ↦ b.val) Subtype.val_injective
      (fun a : A ↦ k a.val)).mp (sum_restrict h A B)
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
    have hp := (finite_normalized_iff r (fun b : B ↦ b.val) Subtype.val_injective
      (fun a : A ↦ k a.val)).mpr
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

private theorem finite_normalized_and_seeds {α β : Type} [Fintype α] [Fintype β]
    (s : α → β) (F : β → Label) (hF : Function.Injective F) (k : α → ℕ)
    (ht : AlgebraicIndependent (RatFunc ℂ)
      (fun a ↦ rawJet (F (s a)) (k a) / value (F (s a)))) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun a ↦ rawJet (F (s a)) (k a) / value (F (s a)))
        (fun b ↦ value (F b))) := by
  have hi := (finite_normalized_iff s F hF k).mpr ht
  apply independent_of_mem_adjoin hi
  let A := Algebra.adjoin (RatFunc ℂ)
    (Set.range (Sum.elim (fun a ↦ rawJet (F (s a)) (k a) / value (F (s a)))
      (fun b ↦ value (F b))))
  have hm (i : α ⊕ β) : (Sum.elim
      (fun a ↦ rawJet (F (s a)) (k a) / value (F (s a))) (fun b ↦ value (F b)) i) ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  rintro (a|b)
  · have h := A.mul_mem (hm (.inl a)) (hm (.inr (s a)))
    change rawJet (F (s a)) (k a) / value (F (s a)) * value (F (s a)) ∈ A at h
    rw [div_mul_cancel₀ _ (value_ne _)] at h
    exact h
  · exact hm (.inr b)

/-- Independent normalized higher derivatives are independent jointly
with every seed value. No limit on the number or orders is imposed. -/
theorem normalized_higher_jets_with_seeds {ι : Type} (s : ι → Label) (k : ι → ℕ)
    (h : AlgebraicIndependent (RatFunc ℂ)
      (fun a ↦ jet ((s a).companion (s a).seedIndex) (k a) /
        series ((s a).companion (s a).seedIndex))) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun a ↦ jet ((s a).companion (s a).seedIndex) (k a) /
          series ((s a).companion (s a).seedIndex))
        (fun b : Label ↦ series (b.companion b.seedIndex))) := by
  apply algebraicIndependent_of_finite_type
  intro S hS
  let A : Set ι := Sum.inl ⁻¹' S
  let B : Set Label := (Sum.inr ⁻¹' S) ∪ s '' A
  have hA : A.Finite := hS.preimage Sum.inl_injective.injOn
  have hB : B.Finite := (hS.preimage Sum.inr_injective.injOn).union (hA.image s)
  let := hA.fintype
  let := hB.fintype
  let r (a : A) : B := ⟨s a.val,Or.inr (Set.mem_image_of_mem _ a.property)⟩
  have hp := finite_normalized_and_seeds r (fun b : B ↦ b.val) Subtype.val_injective
    (fun a : A ↦ k a.val) (h.comp (fun a : A ↦ a.val) Subtype.val_injective)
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

end
end BinomialPowerSums.LucasRelations
