import BinomialPowerSums.SeedMixtureAffineRank
import BinomialPowerSums.CoincidentRepresentatives

/-!
# Linear spans of all derivatives of a family

We work modulo ℂ(z). Every finite change of a representative maps to
zero. The span depends only on the space of rational germs and the
span of a family of mixtures is the sum of its projected spans.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets RationalGermDerivativeFields
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => L ⧸ ground

variable {ι κ : Type*}

/-- The joint linear derivative span in ℂ((z))/ℂ(z). -/
def jetSpan (U : ι → ℕ → ℚ) : Submodule K V :=
  Submodule.span K (Set.range fun p : ι × ℕ => ground.mkQ (jet (U p.1) p.2))

theorem mem_jetSpan (U : ι → ℕ → ℚ) (i : ι) (n : ℕ) :
    ground.mkQ (jet (U i) n) ∈ jetSpan U := Submodule.subset_span ⟨(i,n),rfl⟩

theorem jetSpan_le {U : ι → ℕ → ℚ} {S : Submodule K V} :
    jetSpan U ≤ S ↔ ∀ i n, ground.mkQ (jet (U i) n) ∈ S := by
  refine ⟨fun h i n => h (mem_jetSpan U i n),?_⟩
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,n⟩,rfl⟩
  exact h i n

theorem jetSpan_stable (U : ι → ℕ → ℚ) : reducedConnection.Stable (jetSpan U) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i,n⟩,rfl⟩ := hy
    change ground.mkQ (laurentD (jet (U i) n)) ∈ jetSpan U
    rw [laurentD_jet]
    exact mem_jetSpan _ _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a y hy hd =>
    rw [Connection.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hd)

theorem cyclic_le_jetSpan (U : ι → ℕ → ℚ) (i : ι) : reducedSpan (U i) ≤ jetSpan U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  change (reducedConnection.deriv^[n]) (ground.mkQ (series (U i))) ∈ _
  rw [reduced_jet]
  exact mem_jetSpan U i n

theorem jetSpan_of_germSpan_le [Fintype κ] (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ)
    (h : germSpan U ≤ germSpan W) : jetSpan U ≤ jetSpan W := by
  apply jetSpan_le.mpr
  intro i n
  have h1 : (1 : L) ∈ (jetSpan W).comap ground.mkQ := by
    change ground.mkQ 1 ∈ jetSpan W
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr ground_one]
    exact Submodule.zero_mem _
  have h0 : ground.mkQ (series (U i)) ∈ jetSpan W :=
    Coincident.series_mem_span_of_germs (v := W) (u := U i)
      (h (Submodule.subset_span (Set.mem_range_self i))) _ h1 (fun j => mem_jetSpan W j 0)
  rw [← reduced_jet]
  exact Set.MapsTo.iterate (s := (jetSpan W : Set V)) (jetSpan_stable W) n h0

theorem jetSpan_eq_of_germSpan_eq [Fintype κ] [Fintype ι]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (h : germSpan U = germSpan W) :
    jetSpan U = jetSpan W :=
  le_antisymm (jetSpan_of_germSpan_le U W h.le) (jetSpan_of_germSpan_le W U h.ge)

theorem jetSpan_eq_initial (g : ι → Label) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (g i).solutions) :
    jetSpan U =
    Submodule.span K (Set.range (ground.mkQ ∘ derivatives g U (fun _ => 0))) := by
  apply le_antisymm
  · apply jetSpan_le.mpr
    intro i n
    refine in_initial _ _ (hu i) _ (fun j => ?_) n
    exact Submodule.subset_span ⟨⟨i,j⟩,by simp [derivatives]⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact mem_jetSpan U i (0+j.val)

theorem independent_rank [Fintype ι] (g : ι → Label) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (g i).solutions) (hi : IndependentGerms g U) :
    Module.Finite K (jetSpan U) ∧ Module.finrank K (jetSpan U) = ∑ i, (g i).order := by
  rw [jetSpan_eq_initial g U hu]
  refine ⟨Module.Finite.span_of_finite _ (Set.finite_range _),?_⟩
  rw [finrank_span_eq_card (reduced_independent g U hu hi _),Fintype.card_sigma]
  simp

/-- Sum the different labels of a row of observations. -/
def observed [Fintype κ] (U : κ → ι → ℕ → ℚ) (i : ι) : ℕ → ℚ := ∑ j, U j i

theorem jetSpan_observed [Fintype κ] (f : κ → Label) (hf : Function.Injective f)
    (U : κ → ι → ℕ → ℚ) (hu : ∀ j i, (U j i : SequenceGerm) ∈ (f j).solutions) :
    jetSpan (observed U) = ⨆ j, jetSpan (U j) := by
  apply le_antisymm
  · apply jetSpan_le.mpr
    intro i n
    rw [observed,jet_sum,map_sum]
    exact Submodule.sum_mem _ (fun j _ => (le_iSup (fun a => jetSpan (U a)) j)
      (mem_jetSpan (U j) i n))
  · refine iSup_le fun j => jetSpan_le.mpr fun i n => ?_
    exact cyclic_le_jetSpan (observed U) i
      (projection_mem f hf (fun k => U k i) (fun k => hu k i) j n)

theorem jetSpan_sigma {J : κ → Type*} (U : ∀ j, J j → ℕ → ℚ) :
    jetSpan (fun p : Σ j, J j => U p.1 p.2) = ⨆ j, jetSpan (U j) := by
  apply le_antisymm
  · apply jetSpan_le.mpr
    rintro ⟨j,i⟩ n
    exact (le_iSup (fun a => jetSpan (U a)) j) (mem_jetSpan (U j) i n)
  · refine iSup_le fun j => jetSpan_le.mpr fun i n => ?_
    exact mem_jetSpan (fun p : Σ j, J j => U p.1 p.2) ⟨j,i⟩ n

end
end BinomialPowerSums.SeedMixture
