import BinomialPowerSums.SignedFreedomAllFirst

/-!
# Schedules of simultaneous signed companions

A schedule is a set of pairs of an exponent and a positive companion
index. At each exponent the largest chosen index is called terminal.
There is no restriction at index one. At any larger index one may
choose arbitrarily many terminal rows and up to two other rows.
Both the number of indices per exponent and
the number of recurring exponents can be unbounded.

For any finite restriction we pad unused slots with fresh, sufficiently
large exponents, and apply `signed_repeated_all`. Padding is performed after
restricting so no global gaps in the chosen exponents are needed.
-/

namespace BinomialPowerSums.SignedFreedom

open Coincident Companions CompanionJets PrimeJet SharedPrime
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "L" => LaurentSeries ℂ
local instance scheduleSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance scheduleSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ => rfl

/-- Positive signed rows in range, with at most two exponents per
level above one that also occur at a higher level. -/
def Schedule (S : Set (ℕ × ℕ)) : Prop :=
  (∀ r k, (r,k) ∈ S → 0 < k ∧ k < r/2) ∧
    ∀ k, 2 ≤ k → ∃ a b : ℕ, ∀ r, (r,k) ∈ S → (∃ l, k < l ∧ (r,l) ∈ S) → r=a ∨ r=b

private theorem pad (P V : ℕ → Prop)
    (h : ∃ x y, ∀ i,P i → i=x ∨ i=y) (hP : ∀ i,P i → V i)
    (hV : ∀ n, ∃ t, n < t ∧ V t) :
    ∃ a b, a < b ∧ V a ∧ V b ∧ ∀ i, P i → i=a ∨ i=b := by
  have one (x : ℕ) (h : ∀ i, P i → i=x) :
      ∃ a b, a < b ∧ V a ∧ V b ∧ ∀ i, P i → i=a ∨ i=b := by
    by_cases hx : P x
    · obtain ⟨y,hy,hy'⟩ := hV x
      exact ⟨x,y,hy,hP _ hx,hy',fun _ hi => Or.inl (h _ hi)⟩
    · obtain ⟨y,_,hy⟩ := hV x
      obtain ⟨z,hyz,hz⟩ := hV y
      exact ⟨y,z,hyz,hy,hz,fun i hi => False.elim (hx ((h i hi) ▸ hi))⟩
  obtain ⟨x,y,h⟩ := h
  by_cases hx : P x
  · by_cases hy : P y
    · rcases lt_trichotomy x y with hxy|rfl|hyx
      · exact ⟨x,y,hxy,hP _ hx,hP _ hy,h⟩
      · exact one x (fun _ hi => (h _ hi).elim id id)
      · exact ⟨y,x,hyx,hP _ hy,hP _ hx,fun _ hi => (h _ hi).symm⟩
    · exact one x (fun i hi => (h i hi).resolve_right (fun e => hy (e ▸ hi)))
  · exact one y (fun i hi => (h i hi).resolve_left (fun e => hx (e ▸ hi)))

private abbrev Exponent := {r : ℕ // 4 ≤ r}
private abbrev Early (j : ℕ → ℕ) := {i : Exponent // 1 < j i.val}
private abbrev Slots (j : ℕ → ℕ) := Exponent ⊕ ((ℕ × Bool) ⊕ Early j)

private def slot (j : ℕ → ℕ) (a b : ℕ → Exponent) : Slots j → ℕ × ℕ :=
  Sum.elim (fun i => (i.val, j i.val))
    (Sum.elim (fun z : ℕ × Bool => ((if z.2 then a (z.1+2) else b (z.1+2)).val,z.1+2))
      (fun i : Early j => (i.val.val,1)))

private theorem slots_independent (j : ℕ → ℕ) (a b : ℕ → Exponent)
    (hj : ∀ r,4 ≤ r → 0 < j r ∧ j r < r/2)
    (hp : ∀ k, (a k).val < (b k).val ∧ k < j (a k) ∧ k < j (b k)) :
    AlgebraicIndependent (field seeds) (fun i => series
      (alternatingCompanion (slot j a b i).1 (slot j a b i).2)) := by
  have h := signed_repeated_all (fun i : Exponent => i.val) (fun i => j i.val)
    Subtype.val_injective (fun i => (hj _ i.property).1) (fun i => (hj _ i.property).2)
    (fun i : Early j => i.val) Subtype.val_injective (fun i => i.property)
    (fun n => a (n+2)) (fun n => b (n+2))
    (fun n => n+2) (fun n => (hp (n+2)).1) (fun _ => by omega)
    (fun n => (hp (n+2)).2.1) (fun n => (hp (n+2)).2.2)
    (fun _ _ h => Nat.add_right_cancel h)
  convert h using 1
  funext z
  rcases z with i|i|i <;> rfl

private theorem slots_cover {S : Set (ℕ × ℕ)} (h : Schedule S) (M : ℕ) :
    ∃ (j : ℕ → ℕ) (a b : ℕ → Exponent), (∀ r,4 ≤ r → 0 < j r ∧ j r < r/2) ∧
      (∀ k, (a k).val < (b k).val ∧ k < j (a k) ∧ k < j (b k)) ∧
      ∀ r k,(r,k) ∈ S → r ≤ M → ∃ i, slot j a b i = (r,k) := by
  classical
  let m (r : ℕ) := Nat.findGreatest (fun k => (r,k) ∈ S) r
  let j (r : ℕ) := if r ≤ M then max 1 (m r) else r/2-1
  have hm (r k : ℕ) (hk : (r,k) ∈ S) : k ≤ m r ∧ (r,m r) ∈ S := by
    have hr := (h.1 r k hk).2
    exact ⟨Nat.le_findGreatest (P:=fun n => (r,n) ∈ S) (by omega : k ≤ r) hk,
      Nat.findGreatest_spec (P:=fun n => (r,n) ∈ S) (by omega : k ≤ r) hk⟩
  have hj (r) (hr : 4 ≤ r) : 0 < j r ∧ j r < r/2 := by
    by_cases he : m r = 0
    · dsimp [j]
      split <;> omega
    · have hk := (h.1 r (m r) (Nat.findGreatest_of_ne_zero (P:=fun k => (r,k) ∈ S)
        (n:=r) rfl he)).2
      dsimp [j]
      split <;> omega
  have aux (k : ℕ) :
      ∃ a b : Exponent, a.val < b.val ∧ k < j a ∧ k < j b ∧
        ∀ r, 2 ≤ k → (r,k) ∈ S → r ≤ M → k < j r → r=a.val ∨ r=b.val := by
    let P (r : ℕ) := 2 ≤ k ∧ (r,k) ∈ S ∧ r ≤ M ∧ k < j r
    let V (r : ℕ) := 4 ≤ r ∧ k < j r
    have hp : ∃ a b, ∀ r, P r → r=a ∨ r=b := by
      by_cases h₂ : 2 ≤ k
      · obtain ⟨a,b,hab⟩ := h.2 k h₂
        refine ⟨a,b,fun r ⟨_,hk,hM,he⟩ => hab r hk ⟨m r,?_,(hm r k hk).2⟩⟩
        rw [show j r = max 1 (m r) from if_pos hM] at he
        omega
      · exact ⟨0,0,fun _ hp => False.elim (h₂ hp.1)⟩
    have hv (r) (hp : P r) : V r := by
      have := h.1 r k hp.2.1
      exact ⟨by omega,hp.2.2.2⟩
    have ht (n : ℕ) : ∃ r,n < r ∧ V r := by
      refine ⟨M+n+2*k+8,by omega,by omega,?_⟩
      dsimp [j]
      split <;> omega
    obtain ⟨a,b,hab,ha,hb,hp⟩ := pad P V hp hv ht
    exact ⟨⟨a,ha.1⟩,⟨b,hb.1⟩,hab,ha.2,hb.2,fun r h₂ hr hn hk => hp r ⟨h₂,hr,hn,hk⟩⟩
  choose a b hab ha hb hp using aux
  refine ⟨j,a,b,hj,fun k => ⟨hab k,ha k,hb k⟩,?_⟩
  intro r k hk hM
  have hw := h.1 r k hk
  have hle : k ≤ j r := by
    have := (hm r k hk).1
    rw [show j r = max 1 (m r) from if_pos hM]
    omega
  rcases hle.eq_or_lt with he|he
  · exact ⟨.inl ⟨r,by omega⟩,congrArg (fun n => (r,n)) he.symm⟩
  · rcases k with _|(_|n)
    · omega
    · exact ⟨.inr (.inr ⟨⟨r,by omega⟩,he⟩),rfl⟩
    · rcases hp (n+2) r (by omega) hk hM he with rfl|rfl
      · exact ⟨.inr (.inl (n,true)),rfl⟩
      · exact ⟨.inr (.inl (n,false)),rfl⟩

variable {S : Set (ℕ × ℕ)}

/-- Simultaneous independence over the field generated by all seed
derivatives, for every schedule, finite or infinite. -/
theorem signed_schedule (h : Schedule S) :
    AlgebraicIndependent (field seeds)
      (fun z : S => series (alternatingCompanion z.val.1 z.val.2)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T hT
  let M := hT.toFinset.sup fun z => z.val.1
  obtain ⟨j,a,b,hj,hp,hc⟩ := slots_cover h M
  have hex (z : T) : ∃ i,slot j a b i = z.val.val :=
    hc _ _ z.val.property (Finset.le_sup (f:=fun z : S => z.val.1)
      (hT.mem_toFinset.mpr z.property))
  choose f hf using hex
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    rw [←hf,←hf,hxy]
  convert (slots_independent j a b hj hp).comp f hi using 1
  funext z
  simp only [Function.comp_apply,hf]

theorem signed_schedule_with_seeds (h : Schedule S) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun z : S => series (alternatingCompanion z.val.1 z.val.2))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (signed_schedule h)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

/-- All positive alternating companion indices through exponent nine,
together with the first and one freely chosen index at every larger exponent. -/
def throughNine (u : ℕ → ℕ) : Set (ℕ × ℕ) :=
  {z | 0 < z.2 ∧ z.2 < z.1/2 ∧ (z.1 ≤ 9 ∨ z.2 = 1 ∨ z.2 = u z.1)}

theorem schedule_throughNine (u : ℕ → ℕ) : Schedule (throughNine u) := by
  refine ⟨fun r k hk => ⟨hk.1,hk.2.1⟩,fun k h₂ => ⟨8,9,?_⟩⟩
  rintro r hk ⟨l,hkl,hl⟩
  simp only [throughNine,Set.mem_ofPred_eq] at hk hl
  omega

end
end BinomialPowerSums.SignedFreedom
