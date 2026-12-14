import BinomialPowerSums.QuarticJetGeneration
import BinomialPowerSums.RationalGermDerivativeFields

/-!
# Complete derivative fields of rational quartic representatives

The ordinary quartic solution space has two rational dimensions. Its seed
line contributes two transcendental degrees; a nonseed line contributes
three. The complete space contributes five. All statements retain arbitrary
finite changes to the rational representatives.
-/

namespace BinomialPowerSums.QuarticRepresentativeDerivativeFields

open CompanionJets Companions AperySpace Filter Set
open RationalGermDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)

local instance fieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

abbrev seed : ℕ → ℚ := ordinaryCompanion 4 0
abbrev canonical (i : Fin 2) : ℕ → ℚ := ordinaryCompanion 4 i.val

/-- The distinguished rational seed line in the recurrence-germ space. -/
def seedLine : Submodule ℚ SequenceGerm := Submodule.span ℚ {(seed : SequenceGerm)}

local instance seedLineFinite : FiniteDimensional ℚ seedLine :=
  FiniteDimensional.span_singleton ℚ (seed : SequenceGerm)

/-- The complete derivative field of a single rational representative. -/
abbrev singleField (u : ℕ → ℚ) : IntermediateField K L :=
  field (fun _ : Fin 1 => u)

theorem solutions_finrank : _root_.Module.finrank ℚ V = 2 := by
  have hp : _root_.Module.finrank ℚ (periodSpace 2) = 2 := by
    rw [periodSpace,finrank_span_eq_card
      (evenPowers_linearIndependent Real.transcendental_pi 2)]
    simp
  exact (ordinaryLimitEquiv 3 2).finrank_eq.trans hp

local instance solutionFinite : FiniteDimensional ℚ V :=
  FiniteDimensional.of_finrank_pos (by rw [solutions_finrank]; decide)

theorem seed_mem_solutions : (seed : SequenceGerm) ∈ V :=
  (Label.ordinary 1).companion_mem (Label.ordinary 1).seedIndex

theorem seed_ne_zero : (seed : SequenceGerm) ≠ 0 := by
  intro h
  exact companion_not_eventually_zero (Label.ordinary 1) (Label.ordinary 1).seedIndex
    (Germ.coe_eq.mp h)

theorem canonical_span : germSpan canonical = V := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Label.ordinary 1).companion_mem i
  · rintro x ⟨c,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨c,?_⟩
    change (∑ i : Fin 2, (Germ.coeAddHom (atTop : Filter ℕ)) (c i • canonical i)) = _
    rw [← map_sum]
    apply congrArg (fun u : ℕ → ℚ => (u : SequenceGerm))
    ext n
    simp [canonical,smul_eq_mul]

theorem family_span_le {ι : Type*} (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) : germSpan U ≤ V :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hU i)

theorem canonical_field : field canonical = jetField QuarticJet.labels := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    exact IntermediateField.subset_adjoin K _
      ⟨⟨⟨Label.ordinary 1,rfl⟩,i⟩,Set.mem_univ _,k,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨⟨l,hl⟩,i⟩,_,k,rfl⟩
    have he : l = Label.ordinary 1 := hl
    subst l
    exact IntermediateField.subset_adjoin K _ ⟨(i,k),rfl⟩

theorem jet_mem_full (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V) (k : ℕ) :
    jet u k ∈ jetField QuarticJet.labels := by
  apply jet_mem_of_germ_mem_span (v := canonical) (by
    change (u : SequenceGerm) ∈ germSpan canonical
    rw [canonical_span]
    exact hu) k
    (jetField QuarticJet.labels).toSubalgebra
  intro i n _
  rw [← canonical_field]
  exact IntermediateField.subset_adjoin K _ ⟨(i,n),rfl⟩

theorem seed_jet_mem_initial (k : ℕ) :
    jet seed k ∈ IntermediateField.adjoin K (range fun i : Fin 2 => jet seed i.val) :=
  QuarticJet.initial_mem (Label.ordinary 1) (by simp [QuarticJet.triple])
    (Label.ordinary 1).seedIndex k

theorem jet_mem_three (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V)
    (hn : (u : SequenceGerm) ≠ 0) (k : ℕ) :
    jet u k ∈ IntermediateField.adjoin K (range fun i : Fin 3 => jet u i.val) := by
  obtain ⟨m,hm,A,hA,h⟩ := common_jet_equation (Label.ordinary 1)
  obtain ⟨b,hb⟩ := h u hu (fun hz => hn (Germ.coe_eq.mpr hz))
  apply IntermediateField.adjoin.mono K _ _ ?_
    (jet_mem_of_equation u A (hA.trans_ne one_ne_zero) b hb k)
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,i.isLt.trans_le hm⟩,rfl⟩

theorem seed_and_nonseed_span (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V)
    (hs : (u : SequenceGerm) ∉ seedLine) : germSpan ![u,seed] = V := by
  have hi : LinearIndependent ℚ (fun i : Fin 2 => (![u,seed] i : SequenceGerm)) := by
    apply linearIndependent_fin2.mpr
    refine ⟨seed_ne_zero,?_⟩
    intro a h
    apply hs
    exact Submodule.mem_span_singleton.mpr ⟨a,h⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · apply family_span_le
    intro i
    fin_cases i
    · exact hu
    · exact seed_mem_solutions
  · rw [germSpan,finrank_span_eq_card hi,solutions_finrank]
    rfl

/-- A finite family of field generators is independent when its cardinality
equals the transcendence degree, even if inverse operations are needed. -/
theorem independent_of_field_trdeg {R A ι : Type} [Field R] [Field A] [Algebra R A]
    [Fintype ι] (x : ι → A)
    (hx : Algebra.trdeg R (IntermediateField.adjoin R (range x)) = Fintype.card ι) :
    AlgebraicIndependent R x := by
  let E := IntermediateField.adjoin R (range x)
  let : FaithfulSMul R E :=
    (faithfulSMul_iff_algebraMap_injective R E).mpr (algebraMap R E).injective
  let y (i : ι) : E := ⟨x i,IntermediateField.subset_adjoin R _ (mem_range_self i)⟩
  have hg : IntermediateField.adjoin R (range y) = ⊤ := by
    apply E.lift_injective
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← range_comp]
    rfl
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin R (range y)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp (by rw [hg]; infer_instance)
  have hi := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite R y
    (by simpa only [Cardinal.mk_fintype] using hx.ge)
  exact hi.1.map' (f := E.val) Subtype.val_injective

/-- The seed's two coordinates together with three coordinates of a
prescribed nonseed representative. -/
def adaptedTuple (u : ℕ → ℚ) : Fin 2 ⊕ Fin 3 → L :=
  Sum.elim (fun i => jet seed i.val) (fun i => jet u i.val)

theorem adaptedTuple_generates (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V)
    (hs : (u : SequenceGerm) ∉ seedLine) :
    IntermediateField.adjoin K (range (adaptedTuple u)) = jetField QuarticJet.labels := by
  let E := IntermediateField.adjoin K (range (adaptedTuple u))
  have hseed (k : ℕ) : jet seed k ∈ E := by
    apply IntermediateField.adjoin.mono K _ _ ?_ (seed_jet_mem_initial k)
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i,rfl⟩
  have hn : (u : SequenceGerm) ≠ 0 := fun hz => hs (hz ▸ seedLine.zero_mem)
  have huj (k : ℕ) : jet u k ∈ E := by
    apply IntermediateField.adjoin.mono K _ _ ?_ (jet_mem_three u hu hn k)
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inr i,rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i|i,rfl⟩
    · exact jet_mem_full seed seed_mem_solutions i.val
    · exact jet_mem_full u hu i.val
  · rw [← canonical_field]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    apply jet_mem_of_germ_mem_span (v := ![u,seed]) (by
      change (canonical i : SequenceGerm) ∈ germSpan ![u,seed]
      rw [seed_and_nonseed_span u hu hs]
      exact (Label.ordinary 1).companion_mem i) k
      E.toSubalgebra
    intro j n _
    fin_cases j
    · exact huj n
    · exact hseed n

theorem adaptedTuple_independent (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V)
    (hs : (u : SequenceGerm) ∉ seedLine) : AlgebraicIndependent K (adaptedTuple u) := by
  apply independent_of_field_trdeg
  rw [adaptedTuple_generates u hu hs,QuarticJet.trdeg]
  norm_num

/-- Every nonseed rational quartic germ has three independent initial
derivatives, including arbitrary finite-prefix changes. -/
theorem nonseed_three_independent (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V)
    (hs : (u : SequenceGerm) ∉ seedLine) :
    AlgebraicIndependent K (fun i : Fin 3 => jet u i.val) :=
  (adaptedTuple_independent u hu hs).comp Sum.inr Sum.inr_injective

theorem independent_adjoin_trdeg {R A ι : Type} [Field R] [Field A] [Algebra R A]
    [Fintype ι] (x : ι → A) (hx : AlgebraicIndependent R x) :
    Algebra.trdeg R (IntermediateField.adjoin R (range x)) = Fintype.card ι := by
  let E := IntermediateField.adjoin R (range x)
  let y (i : ι) : E := ⟨x i,IntermediateField.subset_adjoin R _ (mem_range_self i)⟩
  have hi : AlgebraicIndependent R y := AlgebraicIndependent.of_comp E.val hx
  have hg : IntermediateField.adjoin R (range y) = ⊤ := by
    apply E.lift_injective
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← range_comp]
    rfl
  have hb : IsTranscendenceBasis R y := by
    apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [hg]
    infer_instance
  simpa only [Cardinal.mk_fintype] using hb.cardinalMk_eq_trdeg.symm

theorem singleField_three_generated (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V)
    (hn : (u : SequenceGerm) ≠ 0) :
    IntermediateField.adjoin K (range fun i : Fin 3 => jet u i.val) = singleField u := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨((0 : Fin 1),i.val),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨_,k⟩,rfl⟩
    exact jet_mem_three u hu hn k

theorem seedField_two_generated :
    IntermediateField.adjoin K (range fun i : Fin 2 => jet seed i.val) = singleField seed := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨((0 : Fin 1),i.val),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨_,k⟩,rfl⟩
    exact seed_jet_mem_initial k

theorem seedField_trdeg : Algebra.trdeg K (singleField seed) = 2 := by
  rw [← seedField_two_generated]
  simpa using
    independent_adjoin_trdeg (fun i : Fin 2 => jet seed i.val) QuarticJet.seed_independent

/-- A nonseed line has a rational derivative field of transcendence degree
three; the first three derivatives are its specified rational coordinates. -/
theorem nonseedField_trdeg (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V)
    (hs : (u : SequenceGerm) ∉ seedLine) : Algebra.trdeg K (singleField u) = 3 := by
  have hn : (u : SequenceGerm) ≠ 0 := fun hz => hs (hz ▸ seedLine.zero_mem)
  rw [← singleField_three_generated u hu hn]
  simpa using
    independent_adjoin_trdeg (fun i : Fin 3 => jet u i.val)
      (nonseed_three_independent u hu hs)

theorem singleton_span (u : ℕ → ℚ) :
    germSpan (fun _ : Fin 1 => u) = Submodule.span ℚ {(u : SequenceGerm)} := by
  simp [germSpan]

theorem seedLine_finrank : _root_.Module.finrank ℚ seedLine = 1 :=
  finrank_span_singleton seed_ne_zero

theorem seedLine_eq_singleton (u : ℕ → ℚ) (hs : (u : SequenceGerm) ∈ seedLine)
    (hn : (u : SequenceGerm) ≠ 0) : germSpan (fun _ : Fin 1 => u) = seedLine := by
  rw [singleton_span]
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (by rintro _ (rfl : _ = _); exact hs)
  · exact (finrank_span_singleton hn).trans seedLine_finrank.symm

theorem seedLine_field_eq (u : ℕ → ℚ) (hs : (u : SequenceGerm) ∈ seedLine)
    (hn : (u : SequenceGerm) ≠ 0) : singleField u = singleField seed := by
  apply field_eq_of_germSpan_eq
  rw [seedLine_eq_singleton u hs hn,singleton_span]
  rfl

/-- A nonzero seed-line germ has degree two even when its representative
has an exceptional finite prefix and a larger homogeneous differential order. -/
theorem seedLineField_trdeg (u : ℕ → ℚ) (hs : (u : SequenceGerm) ∈ seedLine)
    (hn : (u : SequenceGerm) ≠ 0) : Algebra.trdeg K (singleField u) = 2 := by
  rw [seedLine_field_eq u hs hn]
  exact seedField_trdeg

theorem seedLine_two_generated (u : ℕ → ℚ) (hs : (u : SequenceGerm) ∈ seedLine)
    (hn : (u : SequenceGerm) ≠ 0) :
    IntermediateField.adjoin K (range fun i : Fin 2 => jet u i.val) = singleField u := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨((0 : Fin 1),i.val),rfl⟩
  · rw [seedLine_field_eq u hs hn,← seedField_two_generated]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    apply jet_mem_of_germ_mem_span (v := fun _ : Fin 1 => u) (by
      change (seed : SequenceGerm) ∈ germSpan (fun _ : Fin 1 => u)
      rw [seedLine_eq_singleton u hs hn]
      exact Submodule.subset_span (Set.mem_singleton _)) i.val
      (IntermediateField.adjoin K (range fun i : Fin 2 => jet u i.val)).toSubalgebra
    intro _ k hk
    exact IntermediateField.subset_adjoin K _ ⟨⟨k,hk.trans_lt i.isLt⟩,rfl⟩

theorem seedLine_two_independent (u : ℕ → ℚ) (hs : (u : SequenceGerm) ∈ seedLine)
    (hn : (u : SequenceGerm) ≠ 0) :
    AlgebraicIndependent K (fun i : Fin 2 => jet u i.val) := by
  apply independent_of_field_trdeg
  rw [seedLine_two_generated u hs hn,seedLineField_trdeg u hs hn]
  rfl

end
end BinomialPowerSums.QuarticRepresentativeDerivativeFields
