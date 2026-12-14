import BinomialPowerSums.MixedVariableIndices
import BinomialPowerSums.SignedPrescribedSextic

/-! # Exact and uniform prescribed mixed families

Both signs allow a different positive companion index at every exponent.
The ordinary exponents are arbitrary and distinct, and may form an
infinite family. The exact signed range is at most six prescribed
exponents. For each finite signed cardinality one cutoff works uniformly
for every ordinary family and every index assignment on both signs.
-/

namespace BinomialPowerSums.Coincident.MixedVariable
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open SignedPrescribed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- Actual companion notation for the generic mixed recovery theorem. -/
theorem actual_of_reduced_independence {κ : Type*} {n : ℕ}
    (r j : κ → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i)
    (e k : Fin n → ℕ) (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
        (fun a ↦ series (ordinaryCompanion (r a) (j a)))) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hk i; have := hke i; omega
  have h := of_reduced_independence r j hr hinj hj (fun i ↦ e i-1) k
    (fun i ↦ by have := hmin i; omega) hk
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)] using hke i)
    hlin
  have heq (i : Fin n) : e i-1+1=e i :=
    Nat.sub_add_cancel (by have := hmin i; omega)
  simpa only [heq] using h

/-- At most six arbitrary signed exponents coexist with any distinct
ordinary family. Every companion index on both signs is individual. -/
theorem actual_at_most_six {κ : Type*} {n : ℕ} (hn : n ≤ 6)
    (r j : κ → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i)
    (e : Fin n → ℕ) (he : Function.Injective e)
    (k : Fin n → ℕ) (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
        (fun a ↦ series (ordinaryCompanion (r a) (j a)))) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hk i; have := hke i; omega
  have hi : Function.Injective (fun i ↦ e i-1) := by
    intro i a h
    apply he
    have h₁ := hmin i
    have h₂ := hmin a
    omega
  exact actual_of_reduced_independence r j hr hinj hj e k hk hke
    (reduced_at_most_six hn (fun i ↦ e i-1) hi (fun i ↦ by have := hmin i; omega))

/-- The exact mixed theorem includes all ordinary and alternating seed
values over the original rational function field. -/
theorem actual_at_most_six_with_seeds {κ : Type*} {n : ℕ} (hn : n ≤ 6)
    (r j : κ → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i)
    (e : Fin n → ℕ) (he : Function.Injective e)
    (k : Fin n → ℕ) (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim
        (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
          (fun a ↦ series (ordinaryCompanion (r a) (j a))))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (actual_at_most_six hn r j hr hinj hj e he k hk hke)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

universe u

/-- A single cutoff for each finite signed cardinality works for all
ordinary families and all independently assigned companion indices. -/
theorem uniform_prescribed (n : ℕ) :
    ∃ N : ℕ,∀ {κ : Type u} (r j : κ → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r → (∀ i,0 < j i) →
      ∀ e : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
      ∀ k : Fin n → ℕ,(∀ i,0 < k i) → (∀ i,k i < e i/2) →
      AlgebraicIndependent (field seeds)
        (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
          (fun a ↦ series (ordinaryCompanion (r a) (j a)))) := by
  obtain ⟨N,hN⟩ := uniform_differences n 3
  refine ⟨max (N+1) 4,fun {κ} r j hr hinj hj e he hE k hk hke ↦ ?_⟩
  have hmin (i : Fin n) : 4 ≤ e i := (le_max_right _ _).trans (hE i)
  have hi : Function.Injective (fun i ↦ e i-1) := by
    intro i a h
    apply he
    have h₁ := hmin i
    have h₂ := hmin a
    omega
  have ht (i : Fin n) : N ≤ e i-1 := by
    have h₁ := le_max_left (N+1) 4
    have h₂ := hE i
    omega
  let k' : Option (Fin n) → ℕ := fun o ↦ o.elim 1 k
  have hp (o : Option (Fin n)) :
      k' o < (parameters 3 (fun i ↦ e i-1) o+1)/2 := by
    cases o with
    | none => decide
    | some i =>
      simpa only [k',parameters,Option.elim_some,
        Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)] using hke i
  have h := from_differences r j hr hinj hj 3 (fun i ↦ e i-1) (by decide)
    (fun i ↦ by have := hmin i; omega) k'
    (fun o ↦ by cases o with | none => decide | some i => exact hk i) hp
    (hN (fun i ↦ e i-1) hi ht)
  let q : Fin n ⊕ κ → Option (Fin n) ⊕ κ := Sum.map some id
  have hq : Function.Injective q :=
    Sum.map_injective.mpr ⟨Option.some_injective _,Function.injective_id⟩
  convert h.comp q hq using 1
  funext z
  cases z with
  | inl i =>
    simp only [q,Sum.map_inl,Sum.elim_inl,k',parameters,Option.elim_some,
      Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)]
  | inr a => rfl

/-- The same cardinality cutoff retains every seed value over the
original rational-function field. -/
theorem uniform_prescribed_with_seeds (n : ℕ) :
    ∃ N : ℕ,∀ {κ : Type u} (r j : κ → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r → (∀ i,0 < j i) →
      ∀ e : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
      ∀ k : Fin n → ℕ,(∀ i,0 < k i) → (∀ i,k i < e i/2) →
      AlgebraicIndependent (RatFunc ℂ)
        (Sum.elim
          (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
            (fun a ↦ series (ordinaryCompanion (r a) (j a))))
          (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨N,hN⟩ := uniform_prescribed.{u} n
  refine ⟨N,fun {κ} r j hr hinj hj e he hE k hk hke ↦ ?_⟩
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (hN r j hr hinj hj e he hE k hk hke)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.MixedVariable
