import BinomialPowerSums.SeedMixtureLinearJets

/-!
# Full linear derivative blocks for all labels at once

There is no restriction on simultaneous exponents or intermediate
companion indices in these linear independence statements. The shorter
blocks in the manuscript are obtained by restriction of the full ones.
-/

namespace BinomialPowerSums.SeedMixture

open CompanionJets LucasRelations MixedCompanionGermFields
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

abbrev Rows := Σ f : Label, Fin f.width

theorem rows_independent_germs (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hi : ∀ f, LinearIndependent ℚ (fun j => (U f j : SequenceGerm))) :
    IndependentGerms (fun i : Rows => i.1) (fun i => U i.1 i.2) := by
  intro f
  let e (p : {i : Rows // i.1 = f}) : Fin f.width :=
    Fin.cast (congrArg Label.width p.prop) p.val.2
  have he (p : {i : Rows // i.1 = f}) : (⟨f,e p⟩ : Rows) = p.val := by
    rcases p with ⟨⟨g,j⟩,h⟩
    change g = f at h
    subst g
    rfl
  have hinj : Function.Injective e := by
    intro p q h
    apply Subtype.ext
    rw [← he p,← he q,h]
  convert (hi f).comp e hinj using 1
  funext p
  exact congrArg (fun i : Rows => (U i.1 i.2 : SequenceGerm)) (he p).symm

/-- Simultaneous d-jet blocks, plus the constant, on arbitrary bases of
all recurrence germ spaces. Each block may begin at its own derivative. -/
theorem all_bases_with_one (B : ∀ f : Label, Module.Basis (Fin f.width) ℚ f.solutions)
    (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hu : ∀ f i, (U f i : SequenceGerm) = (B f i).val) (k : Rows → ℕ) :
    LinearIndependent K (fun p : Option (Σ i : Rows, Fin i.1.order) =>
      p.elim (1 : L) (fun i => jet (U i.1.1 i.1.2) (k i.1 + i.2.val))) := by
  refine independent_with_one (fun i : Rows => i.1) (fun i => U i.1 i.2)
    (fun i => by rw [hu]; exact (B _ _).prop) (rows_independent_germs U ?_) k
  exact fun f => germ_independent_of_series_independent _ (representatives_independent f
    (B f) (U f) (hu f))

/-- All shifted canonical blocks, simultaneously in the two infinite
families, with the constant 1. -/
theorem all_canonical_with_one (k : Rows → ℕ) :
    LinearIndependent K (fun p : Option (Σ i : Rows, Fin i.1.order) =>
      p.elim (1 : L) (fun i => jet (i.1.1.companion i.1.2) (k i.1 + i.2.val))) :=
  independent_with_one (fun i : Rows => i.1) (fun i => i.1.companion i.2)
    (fun i => i.1.companion_mem i.2)
    (rows_independent_germs Label.companion (fun f =>
      germ_independent_of_series_independent _ (companions_independent f))) k

/-- Linear independence of the exact derivative tuple displayed in
Theorem 12.1, for arbitrary sets of labels. -/
theorem selected_linearIndependent (t : Set Label) :
    LinearIndependent K (selected t) := by
  let J := Σ f : t, Σ j : Fin f.val.width, Fin (f.val.depth j)
  have h (f : Label) (j : Fin f.width) : f.depth j ≤ f.order := by
    unfold Label.depth
    split <;> omega
  let e (i : J) : Σ a : Rows, Fin a.1.order :=
    ⟨⟨i.1.val,i.2.1⟩,Fin.castLE (h i.1.val i.2.1) i.2.2⟩
  have he : Function.Injective e := by
    rintro ⟨⟨f,hf⟩,j,n⟩ ⟨⟨g,hg⟩,l,m⟩ h
    have hfg : f = g := congrArg (fun p => p.1.1) h
    subst g
    have hj : j = l := Fin.ext (congrArg (fun p => p.1.2.val) h)
    subst l
    have hn : n = m := Fin.ext (congrArg (fun p => p.2.val) h)
    subst m
    rfl
  have hi := (all_canonical_with_one (fun _ => 0)).comp (Option.some ∘ e)
    ((Option.some_injective _).comp he)
  simp only [Function.comp_def,Option.elim_some,e,Fin.val_castLE,zero_add] at hi
  exact hi

end
end BinomialPowerSums.SeedMixture
