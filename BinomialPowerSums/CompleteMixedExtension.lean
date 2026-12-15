import BinomialPowerSums.CompleteMixedFinite

/-!
# Extension by any number of singletons and pairs

In a simultaneous test for both signs one may discard every ordinary
exponent occurring only once and every alternating exponent occurring
at most twice. The same indices may recur at arbitrarily many exponents,
and the two signs may have common exponents. The result is relative to
the field of all seed derivatives.
-/

namespace BinomialPowerSums.CompleteMixed

open Companions PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "E" => field seeds
variable {σ τ : Type*}

theorem extend (r j : σ → ℕ) (s k : τ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hj : ∀ i,0 < j i)
    (hk : ∀ i,0 < k i) (hw : ∀ i,k i < s i/2)
    (hi : ∀ i t,s i = s t → k i = k t → i=t)
    (B : Set (σ ⊕ τ))
    (hb : AlgebraicIndependent E (fun z : B ↦ entries r j s k z.val))
    (ho : ∀ i, Sum.inl i ∉ B → ∀ t, r t = r i → t = i)
    (ha : ∀ i, Sum.inr i ∉ B → ∀ t v, s t = s i → s v = s i → t ≠ i → v ≠ i → t = v) :
    AlgebraicIndependent E (entries r j s k) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro U hu
  let S := Sum.inl ⁻¹' U
  let T := Sum.inr ⁻¹' U
  let _ : Fintype S := (hu.preimage Sum.inl_injective.injOn).fintype
  let _ : Fintype T := (hu.preimage Sum.inr_injective.injOn).fintype
  let f : S ⊕ T → σ ⊕ τ := Sum.map Subtype.val Subtype.val
  let g : U → S ⊕ T := fun z ↦ match z with
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr i,h⟩ => .inr ⟨i,h⟩
  have hfg (z : U) : f (g z) = z.val := by rcases z with ⟨i|i,h⟩ <;> rfl
  have hg : Function.Injective g := fun z w h ↦
    Subtype.ext (by rw [←hfg,←hfg w,h])
  let C := f ⁻¹' B
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) h <;> simp [f] at h ⊢ <;> exact Subtype.ext h
  let c : C → B := fun z ↦ ⟨_,z.property⟩
  have hc : Function.Injective c := fun _ _ h ↦
    Subtype.ext (hf (congrArg (fun z : B ↦ z.val) h))
  have hb' : AlgebraicIndependent E (fun z : C ↦ entries (r ∘ Subtype.val)
      (j ∘ Subtype.val) (s ∘ Subtype.val) (k ∘ Subtype.val) z.val) := by
    convert hb.comp c hc using 1
    funext z
    rcases z with ⟨i|i,h⟩ <;> rfl
  have h' := finite (r ∘ (Subtype.val : S → σ)) (j ∘ Subtype.val)
    (s ∘ (Subtype.val : T → τ)) (k ∘ Subtype.val)
    (fun i ↦ hr _) (fun i ↦ hj _) (fun i ↦ hk _) (fun i ↦ hw _)
    (fun i t h1 h2 ↦ Subtype.ext (hi _ _ h1 h2)) C hb'
    (fun i hn t h ↦ Subtype.ext (ho _ hn _ h))
    (fun i hn t v h1 h2 h3 h4 ↦ Subtype.ext (ha _ hn _ _ h1 h2
      (fun h ↦ h3 (Subtype.ext h)) (fun h ↦ h4 (Subtype.ext h))))
  convert h'.comp g hg using 1
  funext z
  rcases z with ⟨i|i,h⟩ <;> rfl

/-- The part of a mixed family having at least two positions at an
ordinary exponent or at least three at a signed exponent. -/
def core (r : σ → ℕ) (s : τ → ℕ) : Set (σ ⊕ τ) :=
  {z | match z with
    | .inl i => ∃ t, r t = r i ∧ t ≠ i
    | .inr i => ∃ t v, s t = s i ∧ s v = s i ∧ t ≠ i ∧ v ≠ i ∧ t ≠ v}

theorem core_iff (r j : σ → ℕ) (s k : τ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hj : ∀ i,0 < j i)
    (hk : ∀ i,0 < k i) (hw : ∀ i,k i < s i/2)
    (hi : ∀ i t,s i = s t → k i = k t → i=t) :
    AlgebraicIndependent E (entries r j s k) ↔
      AlgebraicIndependent E (fun z : core r s ↦ entries r j s k z.val) := by
  refine ⟨fun h ↦ h.comp _ Subtype.val_injective,fun h ↦
    extend r j s k hr hj hk hw hi _ h ?_ ?_⟩
  · exact fun i hn t h ↦ by_contra fun h' ↦ hn ⟨t,h,h'⟩
  · exact fun i hn t v h1 h2 h3 h4 ↦ by_contra fun h5 ↦ hn ⟨t,v,h1,h2,h3,h4,h5⟩

/-- The entire ordinary family can be retained when at most two
positions per signed exponent are adjoined. -/
theorem append_pairs (r j : σ → ℕ) (s k : τ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hj : ∀ i,0 < j i)
    (hk : ∀ i,0 < k i) (hw : ∀ i,k i < s i/2)
    (hi : ∀ i t,s i = s t → k i = k t → i=t)
    (ha : ∀ i t v, s t = s i → s v = s i → t ≠ i → v ≠ i → t = v)
    (h : AlgebraicIndependent E (fun i ↦ series (ordinaryCompanion (r i) (j i)))) :
    AlgebraicIndependent E (entries r j s k) := by
  apply extend r j s k hr hj hk hw hi (Set.range Sum.inl)
    _ (fun i hn ↦ (hn (Set.mem_range_self i)).elim) (fun i _ ↦ ha i)
  let B : Set (σ ⊕ τ) := Set.range Sum.inl
  have hb (x : B) := x.property
  choose f hf using hb
  have hfi : Function.Injective f := fun x y h ↦
    Subtype.ext (by rw [←hf,←hf y,h])
  convert h.comp f hfi using 1
  funext z
  rw [←hf z]
  rfl

end
end BinomialPowerSums.CompleteMixed
