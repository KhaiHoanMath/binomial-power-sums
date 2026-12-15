import BinomialPowerSums.SignedCompleteRelative
import BinomialPowerSums.SignedFreedomSchedule

/-!
# Freely repeated pairs in signed companion families

For each of arbitrarily many distinct exponents, take any two different
positive companion indices in range. They may vary with the exponent and
repeat without any bound. The whole collection is algebraically independent
over the field of all derivatives of the ordinary and alternating seeds.

More generally, in testing an arbitrary signed collection for independence,
one may delete every exponent carrying only one or two indices. This
strengthens the signed schedule theorem for collections with larger fibers.
-/

namespace BinomialPowerSums.SignedComplete

open Companions CompanionJets PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000

local notation "E" => field seeds
variable {S B : Set (ℕ × ℕ)}

/-- Extend an independent family by any number of signed pairs. If a row
is outside the original family there can be at most one other row of
that exponent in the enlarged family. -/
theorem extend (hw : ∀ r j, (r,j) ∈ S → 0 < j ∧ j < r/2)
    (hb : AlgebraicIndependent E (fun z : B ↦ series (alternatingCompanion z.val.1 z.val.2)))
    (hp : ∀ r j, (r,j) ∈ S → (r,j) ∉ B →
      ∀ k l, (r,k) ∈ S → (r,l) ∈ S → k ≠ j → l ≠ j → k=l) :
    AlgebraicIndependent E (fun z : S ↦ series (alternatingCompanion z.val.1 z.val.2)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T ht
  let _ := ht.fintype
  let r (i : T) := i.val.val.1
  let j (i : T) := i.val.val.2
  let U := Set.range r
  let _ : Fintype U := (Set.finite_range r).fintype
  let e (a : U) := a.val - 1
  let l (i : T) : U := ⟨r i,Set.mem_range_self _⟩
  let A := {i : T | i.val.val ∈ B}
  have hm (i : T) : (r i,j i) ∈ S := i.val.property
  have hj (i : T) := hw _ _ (hm i)
  have hr (a : U) : 4 ≤ a.val := by
    obtain ⟨i,hi⟩ := a.property
    rw [←hi]
    have := hj i
    omega
  have he (a : U) : e a + 1 = a.val := Nat.sub_add_cancel (by have := hr a; omega)
  have hei : Function.Injective e := by
    intro a b h
    exact Subtype.ext (by rw [←he,←he b,h])
  have hrow (i : T) : e (l i) + 1 = r i := he _
  have hl (i k : T) (h : l i=l k) : r i=r k := congrArg (fun a : U ↦ a.val) h
  have hi (i k : T) (h : l i=l k) (h' : j i=j k) : i=k :=
    Subtype.ext (Subtype.ext (Prod.ext (hl i k h) h'))
  have hA : AlgebraicIndependent E (fun i : A ↦
      series (alternatingCompanion (e (l i.val)+1) (j i.val))) := by
    simp only [hrow]
    exact hb.comp (fun i : A ↦ ⟨i.val.val.val,i.property⟩) (by
      intro i k h
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : B ↦ z.val) h))))
  have hpair (i : T) (hn : i ∉ A) (u v : T) (hu : l u=l i) (hv : l v=l i)
      (hui : u≠i) (hvi : v≠i) : u=v := by
    apply hi _ _ (hu.trans hv.symm)
    exact hp _ _ (hm i) hn _ _
      (by rw [←hl u i hu]; exact hm u) (by rw [←hl v i hv]; exact hm v)
      (fun h ↦ hui (hi _ _ hu h)) (fun h ↦ hvi (hi _ _ hv h))
  have h := relative e l j hei (fun a ↦ by have := hr a; unfold e; omega)
    (fun i ↦ (hj i).1) (fun i ↦ by rw [hrow]; exact (hj i).2) hi A hA hpair
  simp only [hrow] at h
  exact h

/-- Keep only exponents at which the collection contains at least
three distinct indices. -/
def core (S : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  {z | z ∈ S ∧ ∃ k l, (z.1,k) ∈ S ∧ (z.1,l) ∈ S ∧ k ≠ z.2 ∧ l ≠ z.2 ∧ k ≠ l}

theorem schedule (hw : ∀ r j, (r,j) ∈ S → 0 < j ∧ j < r/2)
    (h : SignedFreedom.Schedule (core S)) :
    AlgebraicIndependent E (fun z : S ↦ series (alternatingCompanion z.val.1 z.val.2)) := by
  apply extend hw (SignedFreedom.signed_schedule h)
  intro r j hj hn k l hk hl hkj hlj
  exact not_ne_iff.mp fun hne ↦ hn ⟨hj,k,l,hk,hl,hkj,hlj,hne⟩

theorem schedule_with_seeds (hw : ∀ r j, (r,j) ∈ S → 0 < j ∧ j < r/2)
    (h : SignedFreedom.Schedule (core S)) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun z : S ↦ series (alternatingCompanion z.val.1 z.val.2))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=E) _ (schedule hw h)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

/-- No restrictions on collisions between distinct exponents. -/
theorem all_pairs {ι : Type*} (r j k : ι → ℕ) (hr : Function.Injective r)
    (hj : ∀ i, 0 < j i) (hk : ∀ i, j i < k i) (hw : ∀ i, k i < r i/2) :
    AlgebraicIndependent E
      (fun z : ι × Bool ↦ series (alternatingCompanion (r z.1)
        (if z.2 then k z.1 else j z.1))) := by
  let s := fun i ↦ r i - 1
  have he (i : ι) : s i + 1 = r i := by unfold s; have := hw i; omega
  have hinj : Function.Injective s := fun i l h ↦ hr (by rw [←he,←he l,h])
  have hs (i : ι) : 3 ≤ s i := by have := hj i; have := hk i; have := hw i; have := he i; omega
  simpa only [he] using pairs_det s hinj hs j k
    (fun i ↦ det_ne (hs i) (hj i) (hk i) (by rw [he]; exact hw i))

end
end BinomialPowerSums.SignedComplete
