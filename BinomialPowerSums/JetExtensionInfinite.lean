import BinomialPowerSums.JetExtensionPrescribed
import BinomialPowerSums.SeedMixtureOddRelative
import BinomialPowerSums.LastCompanions

/-!
# One infinite family containing the four fifth seed jets

Combine the four-label result with the relative two-jet theorem on
successive odd ordinary exponents. Every other ordinary and signed seed
can contribute one derivative of arbitrary order. Any companion family
independent over the field of all seed derivatives may also be retained.
-/

namespace BinomialPowerSums.JetExtension.Infinite

open CompanionJets LucasRelations PrimeJet
open SeedMixture
open scoped RatFunc LaurentSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local instance infiniteJetFieldAlgebra (s : Set Label) : Algebra K (jetField s) :=
  (jetField s).toSubalgebra.algebra
local instance infiniteSeedFieldAlgebra (s : Set Label) : Algebra K (seedDifferentialField s) :=
  (seedDifferentialField s).toSubalgebra.algebra
local instance infiniteSeedFieldTower (s : Set Label) :
    IsScalarTower K (seedDifferentialField s) L :=
  .of_algebraMap_eq (R := K) (S := seedDifferentialField s) (A := L) fun _ => rfl

/-- The fourth row is F₅ in the order F₃, F₄, T₃, F₅, F₇, ... -/
def count (j : ℕ) := if j = 3 then 4 else 2

abbrev Index := Σ j : ℕ, Fin (count j)

def value (p : Index) : L :=
  jet ((OddSeeds.labels p.1).companion (OddSeeds.labels p.1).seedIndex) p.2.val

private def segment (n : ℕ) : Set Index := {p | p.1 < n}

private theorem first_label (i : ℕ) (hi : i < 4) :
    OddSeeds.labels i ∈ labels ∧
      count i = (OddSeeds.labels i).depth (OddSeeds.labels i).seedIndex := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl|rfl
  · exact ⟨Or.inr (Or.inl rfl),by decide⟩
  · exact ⟨Or.inr (Or.inr (Or.inl rfl)),by decide⟩
  · exact ⟨Or.inr (Or.inr (Or.inr rfl)),by decide⟩
  · exact ⟨Or.inl rfl,by decide⟩

private theorem first : AlgebraicIndepOn K value (segment 4) := by
  let e (p : segment 4) : JetIndex labels :=
    ⟨⟨⟨OddSeeds.labels p.val.1,(first_label _ p.prop).1⟩,(OddSeeds.labels p.val.1).seedIndex⟩,
      ⟨p.val.2.val,p.val.2.isLt.trans_eq (first_label _ p.prop).2⟩⟩
  have he : Function.Injective e := by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ h
    have hik : OddSeeds.labels i = OddSeeds.labels k :=
      congrArg (fun p : JetIndex labels => p.1.1.val) h
    obtain rfl := OddSeeds.labels_injective hik
    have hjl : j.val = l.val := congrArg (fun p : JetIndex labels => p.2.val) h
    exact Subtype.ext (congrArg (Sigma.mk i) (Fin.ext hjl))
  have h := prescribed_independent (Set.Subset.refl labels)
  exact (h.map' (f := (jetField labels).val) (jetField labels).val.injective).comp e he

private theorem lower_mem (j n : ℕ) (h : j < n+4) :
    OddSeeds.labels j ∈ OddSeeds.outer (2*(n+2)+3) := by
  match j with
  | 0 => exact OddSeeds.ordinary_mem (by omega)
  | 1 => exact OddSeeds.ordinary_mem (by omega)
  | 2 => exact OddSeeds.dixon_mem (by omega)
  | j+3 => exact OddSeeds.ordinary_mem (by omega)

private theorem initial (n : ℕ) : AlgebraicIndepOn K value (segment (n+4)) := by
  induction n with
  | zero => exact first
  | succ n ih =>
    let E := seedDifferentialField (OddSeeds.outer (2*(n+2)+3))
    let x (p : segment (n+4)) := value p.val
    let y (i : Fin 2) := jet (Companions.ordinaryCompanion (2*(n+2)+3) 0) i.val
    have hx : AlgebraicIndependent K x := ih
    have hy : AlgebraicIndependent E y := OddSeeds.relative_pair (n+2) (by omega)
    have hr : Set.range x ⊆ Set.range (algebraMap E L) := by
      rintro _ ⟨p,rfl⟩
      exact ⟨⟨x p,seed_jet_mem _ ⟨_,lower_mem _ n p.prop⟩ p.val.2.val⟩,rfl⟩
    have h := hx.sumElim_of_tower (S := E) hr hy
    let tag : Fin 2 ⊕ segment (n+4) → ℕ × ℕ := Sum.elim
      (fun i => (n+4,i.val)) (fun p => (p.val.1,p.val.2.val))
    have hex (p : segment (n+1+4)) :
        ∃ z, tag z = (p.val.1,p.val.2.val) ∧ Sum.elim y x z = value p.val := by
      rcases p with ⟨⟨j,k⟩,hj⟩
      change j < n+1+4 at hj
      by_cases hj' : j = n+4
      · subst j
        have hk : k.val < 2 := by simpa [count] using k.isLt
        exact ⟨.inl ⟨k.val,hk⟩,rfl,rfl⟩
      · exact ⟨.inr ⟨⟨j,k⟩,show j < n+4 by omega⟩,rfl,rfl⟩
    choose e he he' using hex
    have hi : Function.Injective e := by
      rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ hh
      have heq := congrArg tag hh
      rw [he,he] at heq
      have hik : i = k := (Prod.mk.inj heq).1
      subst k
      have hjl : j.val = l.val := (Prod.mk.inj heq).2
      exact Subtype.ext (congrArg (Sigma.mk i) (Fin.ext hjl))
    change AlgebraicIndependent K (fun p : segment (n+1+4) => value p.val)
    rw [← show Sum.elim y x ∘ e = (fun p => value p.val) from funext he']
    exact h.comp e hi

/-- Four initial F₅ jets, initial pairs at every higher odd ordinary
exponent and the three initial pairs at F₃, F₄ and T₃. -/
theorem simultaneous : AlgebraicIndependent K value := by
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  obtain ⟨n,hn⟩ := (ht.image (fun p => p.1)).bddAbove
  let e (p : t) : segment (n+4) :=
    ⟨p.val,show p.val.1 < n+4 by
      have h : p.val.1 ≤ n := hn (Set.mem_image_of_mem _ p.prop)
      omega⟩
  exact (initial n).comp e (fun _ _ h => Subtype.ext (congrArg (fun q : segment (n+4) => q.val) h))

abbrev Other := ↥((Set.range OddSeeds.labels)ᶜ)

def allSeeds (d : Label → ℕ) : Index ⊕ Other → L := Sum.elim value
  (fun f => jet (f.val.companion f.val.seedIndex) (d f.val))

theorem allSeeds_independent (d : Label → ℕ) : AlgebraicIndependent K (allSeeds d) := by
  apply seed_field_family_with_remaining_jets _ _ simultaneous _ d
  exact fun p => seed_jet_mem _ ⟨OddSeeds.labels p.1,Set.mem_range_self _⟩ p.2.val

local instance infiniteAllAlgebra : Algebra K (field seeds) := (field seeds).toSubalgebra.algebra
local instance infiniteAllTower : IsScalarTower K (field seeds) L :=
  .of_algebraMap_eq (R := K) (S := field seeds) (A := L) fun _ => rfl

theorem with_companions {ι : Type} {u : ι → L}
    (hu : AlgebraicIndependent (field seeds) u) (d : Label → ℕ) :
    AlgebraicIndependent K (Sum.elim u (allSeeds d)) := by
  apply (allSeeds_independent d).sumElim_of_tower (S := field seeds) _ hu
  have hm (f : Label) (n : ℕ) : jet (f.companion f.seedIndex) n ∈ field seeds :=
    IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,n,rfl⟩
  rintro _ ⟨i|j,rfl⟩
  · exact ⟨(⟨_,hm (OddSeeds.labels i.1) i.2.val⟩ : field seeds),rfl⟩
  · exact ⟨(⟨_,hm j.val (d j.val)⟩ : field seeds),rfl⟩

theorem with_last_companions (d : Label → ℕ) :
    AlgebraicIndependent K (Sum.elim Coincident.LastCompanions.values (allSeeds d)) :=
  with_companions Coincident.LastCompanions.independent d

end
end BinomialPowerSums.JetExtension.Infinite
