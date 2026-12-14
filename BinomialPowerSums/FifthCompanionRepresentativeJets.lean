import BinomialPowerSums.FifthCompanionTranscendenceBasis
import BinomialPowerSums.CompanionJetBasisChange

/-!
# Fifth-power derivative bases for arbitrary rational representatives

Every rational basis of the fifth-power minimal recurrence space, with
arbitrary rational representatives of its three germs, has twelve
independent initial jets. These jets rationally generate the full
derivative field. Finite changes to any representative are allowed.
-/

namespace BinomialPowerSums.FifthCompanionRepresentatives

open CompanionJets Companions AperySpace FactorCriterion Set Filter
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "S" => Label.solutions (Label.ordinary 2)

local instance : Algebra K (FractionRing (MvPolynomial (Fin 3 × Fin 4) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin 3 × Fin 4) K)

/-- The full derivative field of the chosen three rational sequences. -/
def field (U : Fin 3 → ℕ → ℚ) : IntermediateField K L :=
  IntermediateField.adjoin K (range fun p : Fin 3 × ℕ ↦ jet (U p.1) p.2)

local instance (U : Fin 3 → ℕ → ℚ) : Algebra K (field U) :=
  (field U).toSubalgebra.algebra
local instance (U : Fin 3 → ℕ → ℚ) : _root_.Module K (field U) :=
  @Algebra.toModule K (field U) _ _ inferInstance

/-- The specified twelve initial derivatives, in their actual full field. -/
def initialTuple (U : Fin 3 → ℕ → ℚ) (p : Fin 3 × Fin 4) : field U :=
  ⟨jet (U p.1) p.2.val,IntermediateField.subset_adjoin K _ ⟨(p.1,p.2.val),rfl⟩⟩

section Basis

variable (B : _root_.Module.Basis (Fin 3) ℚ S) (U : Fin 3 → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val)
include B hU

private theorem canonical_mem_span (j : Fin 3) :
    (ordinaryCompanion 5 j.val : SequenceGerm) ∈
      Submodule.span ℚ (range fun i ↦ (U i : SequenceGerm)) := by
  let x : S := ⟨_,(Label.ordinary 2).companion_mem j⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨B.repr x,?_⟩
  have he := congrArg (S).subtype (B.sum_repr x)
  rw [map_sum] at he
  simpa only [hU,map_smul,Submodule.subtype_apply,x,Label.companion,Nat.reduceAdd] using he

/-- Four derivatives of each arbitrary rational basis representative
are jointly algebraically independent over the rational function field. -/
theorem twelve_jets_independent :
    AlgebraicIndependent K (fun p : Fin 3 × Fin 4 ↦ jet (U p.1) p.2.val) :=
  jets_independent_of_germ_span (fun j : Fin 3 ↦ ordinaryCompanion 5 j.val) U 4
    FifthCompanionJets.twelve_laurent_jets_independent (canonical_mem_span B U hU)

private theorem representative_mem (i : Fin 3) : (U i : SequenceGerm) ∈ S := by
  rw [hU]
  exact (B i).property

private theorem representative_not_eventually_zero (i : Fin 3) :
    ¬∀ᶠ n in atTop, U i n = 0 := by
  intro h
  have hz : (U i : SequenceGerm) = 0 := Germ.coe_eq.mpr h
  exact B.ne_zero i (Subtype.ext ((hU i).symm.trans hz))

/-- Every higher derivative of every representative is rational in
the same twelve initial jets. -/
theorem jet_mem_initial (i : Fin 3) (k : ℕ) :
    jet (U i) k ∈ IntermediateField.adjoin K
      (range fun p : Fin 3 × Fin 4 ↦ jet (U p.1) p.2.val) := by
  obtain ⟨m,hm,A,hA,h⟩ := common_jet_equation (Label.ordinary 2)
  obtain ⟨b,hb⟩ := h (U i) (representative_mem B U hU i)
    (representative_not_eventually_zero B U hU i)
  refine IntermediateField.adjoin.mono K _ _ ?_
    (jet_mem_of_equation (U i) A (hA.trans_ne one_ne_zero) b hb k)
  rintro _ ⟨j,rfl⟩
  exact ⟨(i,⟨j.val,j.isLt.trans_le hm⟩),rfl⟩

theorem initialTuple_independent : AlgebraicIndependent K (initialTuple U) :=
  AlgebraicIndependent.of_comp (field U).val (twelve_jets_independent B U hU)

/-- The actual twelve Laurent series generate the full representative
field, with every higher derivative included. -/
theorem twelve_jets_generate :
    IntermediateField.adjoin K (range fun p : Fin 3 × Fin 4 ↦
      jet (U p.1) p.2.val) = field U := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact (initialTuple U p).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    exact jet_mem_initial B U hU i k

/-- The twelve specified jets generate the full derivative field
rationally, for the chosen basis and all its finite-prefix changes. -/
theorem initialTuple_generates :
    IntermediateField.adjoin K (range (initialTuple U)) = ⊤ := by
  apply (field U).lift_injective
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
  exact twelve_jets_generate B U hU

/-- The prescribed derivative basis is independent of the chosen
rational basis of solution germs and of its representatives. -/
theorem initialTuple_transcendenceBasis : IsTranscendenceBasis K (initialTuple U) := by
  apply (initialTuple_independent B U hU).isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin K (range (initialTuple U)) := by
    rw [initialTuple_generates B U hU]
    trivial
  exact isAlgebraic_algebraMap (A := field U)
    (⟨x,hx⟩ : IntermediateField.adjoin K (range (initialTuple U)))

theorem trdeg_twelve : Algebra.trdeg K (field U) = 12 := by
  simpa using (initialTuple_transcendenceBasis B U hU).cardinalMk_eq_trdeg.symm

/-- The complete field for any chosen representatives is a rational
function field in their twelve specified initial derivatives. -/
def rationalEquiv : FractionRing (MvPolynomial (Fin 3 × Fin 4) K) ≃ₐ[K] field U := by
  let T := IntermediateField.adjoin K (range fun p : Fin 3 × Fin 4 ↦
    jet (U p.1) p.2.val)
  let : Algebra K T := T.toSubalgebra.algebra
  let : Algebra K (field U) := (field U).toSubalgebra.algebra
  let e : FractionRing (MvPolynomial (Fin 3 × Fin 4) K) ≃ₐ[K] T :=
    (twelve_jets_independent B U hU).aevalEquivField
  let f : T ≃ₐ[K] field U :=
    IntermediateField.equivOfEq (twelve_jets_generate B U hU)
  exact e.trans f

end Basis

/-- Rational generation also transfers to any least-order annihilator,
with no specified coefficients for its recurrence. -/
theorem minimal_recurrence_generates
    (Q : Fin 4 → K) (hl : Q (Fin.last 3) ≠ 0)
    (hf : Ann Q (Label.ordinary 2).source)
    (B : _root_.Module.Basis (Fin 3) ℚ (rationalSolutions Q))
    (U : Fin 3 → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    IntermediateField.adjoin K (range (initialTuple U)) = ⊤ := by
  have transfer (T : Submodule ℚ SequenceGerm) (hT : T = S)
      (B : _root_.Module.Basis (Fin 3) ℚ T)
      (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
      IntermediateField.adjoin K (range (initialTuple U)) = ⊤ := by
    subst T
    exact initialTuple_generates B U hU
  exact transfer (rationalSolutions Q) ((Label.ordinary 2).solution_space Q hl hf) B hU

/-- The full basis assertion applies to the rational solution space
of every least-order fifth-power annihilating recurrence. -/
theorem minimal_recurrence_basis
    (Q : Fin 4 → K) (hl : Q (Fin.last 3) ≠ 0)
    (hf : Ann Q (Label.ordinary 2).source)
    (B : _root_.Module.Basis (Fin 3) ℚ (rationalSolutions Q))
    (U : Fin 3 → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    IsTranscendenceBasis K (initialTuple U) := by
  have transfer (T : Submodule ℚ SequenceGerm) (hT : T = S)
      (B : _root_.Module.Basis (Fin 3) ℚ T)
      (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
      IsTranscendenceBasis K (initialTuple U) := by
    subst T
    exact initialTuple_transcendenceBasis B U hU
  exact transfer (rationalSolutions Q) ((Label.ordinary 2).solution_space Q hl hf) B hU

/-- The complete derivative field of any rational basis of any minimal
fifth-power recurrence has transcendence degree twelve. -/
theorem minimal_recurrence_trdeg
    (Q : Fin 4 → K) (hl : Q (Fin.last 3) ≠ 0)
    (hf : Ann Q (Label.ordinary 2).source)
    (B : _root_.Module.Basis (Fin 3) ℚ (rationalSolutions Q))
    (U : Fin 3 → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    Algebra.trdeg K (field U) = 12 := by
  simpa using (minimal_recurrence_basis Q hl hf B U hU).cardinalMk_eq_trdeg.symm

end
end BinomialPowerSums.FifthCompanionRepresentatives
