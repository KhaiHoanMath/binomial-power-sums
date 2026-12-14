import BinomialPowerSums.QuarticRepresentativeDerivativeTower

/-!
# Joint complete derivative fields for quartic and signed cubic families

The two signed cubic derivatives are independent over the whole ordinary
quartic derivative field. Consequently every finite rational quartic family
can be combined with the complete signed cubic field, adding precisely two
transcendental degrees. The assertion concerns actual analytic derivative
fields and uses no extension of standalone Picard--Vessiot automorphisms.
-/

namespace BinomialPowerSums.QuarticRepresentativeDerivativeFields

open CompanionJets Companions AperySpace Filter Set RationalGermDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "D" => Label.solutions (Label.alternating 0)

local instance dixonFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

local instance dixonFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

abbrev dixon : ℕ → ℚ := fun n => (alternating 3 n : ℚ)

theorem dixon_eq_companion : dixon = alternatingCompanion 3 0 := by
  ext n
  simp [dixon]

theorem dixon_initial_generated :
    IntermediateField.adjoin K (range fun i : Fin 2 => jet dixon i.val) = singleField dixon := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨((0 : Fin 1),i.val),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨_,k⟩,rfl⟩
    rw [dixon_eq_companion]
    exact QuarticJet.initial_mem (Label.alternating 0)
      (by simp [QuarticJet.triple]) (Label.alternating 0).seedIndex k

theorem family_field_le_full {ι : Type*} (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) : field U ≤ jetField QuarticJet.labels := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨⟨i,k⟩,rfl⟩
  exact jet_mem_full (U i) (hU i) k

/-- The compositum with the complete signed cubic derivative field. -/
def withDixon {ι : Type*} (U : ι → ℕ → ℚ) : IntermediateField K L :=
  singleField dixon ⊔ field U

/-- Two signed cubic coordinates remain independent jointly with every
coordinate of a finite rational quartic derivative field. -/
theorem withDixon_coordinates {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    HasCoordinates (withDixon U) (spanDegree U+2) := by
  obtain ⟨x,hx,hgen⟩ := family_coordinates U hU
  have hm (i : Fin (spanDegree U)) : x i ∈ jetField QuarticJet.labels := by
    apply family_field_le_full U hU
    rw [← hgen]
    exact IntermediateField.subset_adjoin K _ (mem_range_self i)
  have hi : AlgebraicIndependent K
      (Sum.elim (fun i : Fin 2 => jet dixon i.val) x) :=
    hx.sumElim_of_tower (S := jetField QuarticJet.labels)
      (by rintro _ ⟨i,rfl⟩; exact ⟨⟨_,hm i⟩,rfl⟩) QuarticJet.dixon_over_quartic
  have hg : IntermediateField.adjoin K
      (range (Sum.elim (fun i : Fin 2 => jet dixon i.val) x)) = withDixon U := by
    rw [Set.Sum.elim_range,IntermediateField.adjoin_union,dixon_initial_generated,hgen]
    rfl
  have h := coordinates_of_tuple _ hi
  rw [hg] at h
  simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_comm] using h

theorem withDixon_trdeg {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    Algebra.trdeg K (withDixon U) = ↑(spanDegree U+2) :=
  (withDixon_coordinates U hU).trdeg

/-- The complete signed cubic field contributes exactly two degrees over
every finite rational quartic derivative field. -/
theorem dixon_relative_trdeg {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    Algebra.trdeg (field U)
      (IntermediateField.extendScalars (show field U ≤ withDixon U from le_sup_right)) = 2 := by
  let T := IntermediateField.extendScalars (show field U ≤ withDixon U from le_sup_right)
  have hT : Algebra.trdeg K T = ↑(spanDegree U+2) := withDixon_trdeg U hU
  simpa using finite_tower_trdeg (family_trdeg U hU) hT

theorem withDixon_relative_trdeg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ V)
    (h : germSpan U ≤ germSpan W) :
    Algebra.trdeg (withDixon U)
      (IntermediateField.extendScalars
        (show withDixon U ≤ withDixon W from
          sup_le_sup le_rfl (field_le_of_germSpan_le U W h))) =
      ↑(spanDegree W-spanDegree U) := by
  let T := IntermediateField.extendScalars
    (show withDixon U ≤ withDixon W from
      sup_le_sup le_rfl (field_le_of_germSpan_le U W h))
  have hT : Algebra.trdeg K T = ↑(spanDegree W+2) := withDixon_trdeg W hW
  have ht := finite_tower_trdeg (withDixon_trdeg U hU) hT
  simpa only [Nat.add_sub_add_right] using ht

theorem dixon_ne_zero : (dixon : SequenceGerm) ≠ 0 := by
  intro hz
  rw [dixon_eq_companion] at hz
  exact companion_not_eventually_zero (Label.alternating 0) (Label.alternating 0).seedIndex
    (Germ.coe_eq.mp hz)

theorem dixon_solution_space : D = Submodule.span ℚ {(dixon : SequenceGerm)} := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c (0 : Fin 1),?_⟩
    apply Germ.coe_eq.mpr
    filter_upwards with n
    change c (0 : Fin 1) * dixon n = ∑ i : Fin 1, c i * alternatingCompanion 3 i.val n
    simp [dixon]
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    rw [dixon_eq_companion]
    exact (Label.alternating 0).companion_mem (Label.alternating 0).seedIndex

theorem signed_field_eq_dixon {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ D)
    (hn : germSpan U ≠ ⊥) : field U = singleField dixon := by
  have hle : germSpan U ≤ Submodule.span ℚ {(dixon : SequenceGerm)} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← dixon_solution_space]
    exact hU i
  let : FiniteDimensional ℚ (germSpan U) :=
    FiniteDimensional.span_of_finite ℚ (finite_range _)
  have hpos : 0 < _root_.Module.finrank ℚ (germSpan U) := by
    by_contra! h
    exact hn (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
  apply field_eq_of_germSpan_eq
  rw [singleton_span]
  exact Submodule.eq_of_le_of_finrank_le hle
    (by rw [finrank_span_singleton dixon_ne_zero]; exact hpos)

theorem field_sum {ι κ : Type*} (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) :
    field (Sum.elim U W) = field U ⊔ field W := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i|j,k⟩,rfl⟩
    · exact le_sup_left (IntermediateField.subset_adjoin K _ ⟨(i,k),rfl⟩)
    · exact le_sup_right (IntermediateField.subset_adjoin K _ ⟨(j,k),rfl⟩)
  · apply sup_le
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨i,k⟩,rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨(Sum.inl i,k),rfl⟩
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨j,k⟩,rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨(Sum.inr j,k),rfl⟩

def mixedSpanDegree {ι κ : Type*} (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) : ℕ :=
  spanDegree U + if germSpan W = ⊥ then 0 else 2

/-- A complete joint rational-coordinate theorem for arbitrary finite,
possibly dependent quartic and signed cubic solution families. -/
theorem mixed_family_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ D) :
    HasCoordinates (field (Sum.elim U W))
      (spanDegree U + if germSpan W = ⊥ then 0 else 2) := by
  classical
  rw [field_sum]
  by_cases hz : germSpan W = ⊥
  · rw [if_pos hz,field_eq_bot_of_span_eq_bot W hz,sup_bot,Nat.add_zero]
    exact family_coordinates U hU
  · rw [if_neg hz,signed_field_eq_dixon W hW hz,sup_comm]
    exact withDixon_coordinates U hU

theorem mixed_family_trdeg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ D) :
    Algebra.trdeg K (field (Sum.elim U W)) =
      ↑(spanDegree U + if germSpan W = ⊥ then 0 else 2) :=
  (mixed_family_coordinates U W hU hW).trdeg

theorem mixed_family_rational {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ D) :
    Nonempty (FractionRing (MvPolynomial (Fin (mixedSpanDegree U W)) K) ≃ₐ[K]
      field (Sum.elim U W)) :=
  (mixed_family_coordinates U W hU hW).rational

theorem mixed_field_mono {ι κ μ ν : Type*} [Fintype μ] [Fintype ν]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (U' : μ → ℕ → ℚ) (W' : ν → ℕ → ℚ)
    (hU : germSpan U ≤ germSpan U') (hW : germSpan W ≤ germSpan W') :
    field (Sum.elim U W) ≤ field (Sum.elim U' W') := by
  rw [field_sum,field_sum]
  exact sup_le_sup (field_le_of_germSpan_le U U' hU)
    (field_le_of_germSpan_le W W' hW)

/-- Exact successive degrees for any nested pair of finite quartic and
signed-cubic collections, retaining every derivative at each stage. -/
theorem mixed_relative_trdeg {ι κ μ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (U' : μ → ℕ → ℚ) (W' : ν → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ D)
    (hU' : ∀ i, (U' i : SequenceGerm) ∈ V) (hW' : ∀ i, (W' i : SequenceGerm) ∈ D)
    (hUU : germSpan U ≤ germSpan U') (hWW : germSpan W ≤ germSpan W') :
    Algebra.trdeg (field (Sum.elim U W))
      (IntermediateField.extendScalars (mixed_field_mono U W U' W' hUU hWW)) =
      ↑(mixedSpanDegree U' W'-mixedSpanDegree U W) := by
  let T := IntermediateField.extendScalars (mixed_field_mono U W U' W' hUU hWW)
  have hT : Algebra.trdeg K T = mixedSpanDegree U' W' := mixed_family_trdeg U' W' hU' hW'
  exact finite_tower_trdeg (mixed_family_trdeg U W hU hW) hT

end
end BinomialPowerSums.QuarticRepresentativeDerivativeFields
