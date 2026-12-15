import BinomialPowerSums.JetAffineIndices
import BinomialPowerSums.SeedMixtureLinearJets

/-!
# Shifts and changes of recurrence representatives

For a rational recurrence germ each block of d consecutive derivatives
generates the entire derivative field. Here d is the seed order.
This applies to inhomogeneous as well as homogeneous rows. In the
quotient by rational functions it follows by evaluating a shifted
basis of the simple seed module.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ



open SeedMixture RationalGermDerivativeFields
attribute [local instance] FifthComplex.parameter

local instance (priority := 2300) tailsBase (S : IntermediateField K L) : Algebra K S :=
  S.toSubalgebra.algebra
local instance (priority := 2301) tailsModule (S : IntermediateField K L) : Module K S :=
  @Algebra.toModule K S _ _ (tailsBase S)
local instance (priority := 2300) tailsTower (S : IntermediateField K L) :
    IsScalarTower K S L := IntermediateField.isScalarTower_mid' S

private theorem in_shifted {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (b : Module.Basis (Fin n) F V) (w : Fin n → V) (hi : LinearIndependent F w) (v : V) :
    ∃ c : Fin n → F, ∑ i, c i • w i = v := by
  let : Module.Finite F V := Module.Finite.of_basis b
  have hs := hi.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm
  apply (Submodule.mem_span_range_iff_exists_fun F).mp
  rw [hs]
  trivial

/-- Containing one entire block suffices. The starting derivative can
be chosen after fixing the intermediate field. -/
theorem mem_of_consecutive (f : Label) (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ f.solutions)
    (E : IntermediateField K L) (s : ℕ) (h : ∀ j : Fin f.order, jet u (s + j.val) ∈ E)
    (k : ℕ) : jet u k ∈ E := by
  have hex : ∃ c : Fin f.order → K, ∑ i, c i • vector f (s+i.val) = vector f k := by
    refine in_shifted (F:=K) (V:=block f) (n:=f.order) (basis f)
      (fun i => vector f (s+i.val)) ?_ (vector f k)
    convert shifted_vectors f s using 1
  obtain ⟨c,hc⟩ := hex
  have he := congrArg (evaluate ground f u) hc
  simp only [map_sum,map_smul,evaluate_all ground ground_stable ground_one f u hu] at he
  let x := ∑ i, c i • jet u (s+i.val)
  have hx : x ∈ E := E.sum_mem fun i _ => E.smul_mem (h i)
  have hg : jet u k - x ∈ (⊥ : IntermediateField K L) := by
    apply (Submodule.Quotient.mk_eq_zero ground).mp
    rw [← Submodule.mkQ_apply,map_sub,sub_eq_zero]
    simp only [x,map_sum,map_smul,he]
  exact sub_add_cancel (jet u k) x ▸ E.add_mem ((show (⊥ : IntermediateField K L) ≤ E from bot_le) hg) hx

/-- One row with arbitrary finite changes at the beginning. -/
theorem row_congr (u v : ℕ → ℚ) (h : (u : SequenceGerm) = v) :
    IntermediateField.adjoin K (range (jet u)) =
      IntermediateField.adjoin K (range (jet v)) := by
  have hr (w : ℕ → ℚ) : field (fun _ : Unit => w) = IntermediateField.adjoin K (range (jet w)) := by
    unfold field
    congr 1
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨i.2,hi⟩,fun ⟨i,hi⟩ => ⟨((),i),hi⟩⟩
  rw [← hr,← hr]
  apply field_eq_of_germSpan_eq
  simp only [germSpan,h]

theorem row_tail (f : Label) (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ f.solutions) (s : ℕ) :
    IntermediateField.adjoin K (range fun k => jet u (s+k)) =
      IntermediateField.adjoin K (range (jet u)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨k,rfl⟩
    exact ⟨s+k,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨k,rfl⟩
    exact mem_of_consecutive f u hu _ s
      (fun j => IntermediateField.subset_adjoin _ _ (mem_range_self j.val)) k

section Rows
variable {ι : Type} {x y : ι → ℕ → L}
    (h : ∀ i, IntermediateField.adjoin K (range (x i)) =
      IntermediateField.adjoin K (range (y i)))

include h

theorem same_rows (s : Set ι) :
    IntermediateField.adjoin K (rows x s) = IntermediateField.adjoin K (rows y s) := by
  have he (z : ι → ℕ → L) (E : IntermediateField K L) :
      IntermediateField.adjoin K (rows z s) ≤ E ↔
        ∀ i ∈ s, IntermediateField.adjoin K (range (z i)) ≤ E := by
    simp only [IntermediateField.adjoin_le_iff]
    constructor
    · intro hz i hi
      rintro _ ⟨k,rfl⟩
      exact hz ⟨i,hi,k,rfl⟩
    · rintro hz _ ⟨i,hi,k,rfl⟩
      exact hz i hi (mem_range_self k)
  exact eq_of_forall_ge_iff fun E => by simp_rw [he,h]

theorem same_row_over (i : ι) (E : IntermediateField K L) :
    IntermediateField.adjoin E (range (x i)) =
      IntermediateField.adjoin E (range (y i)) := by
  refine eq_of_forall_ge_iff fun T => ?_
  have he (z : ℕ → L) :
      IntermediateField.adjoin E (range z) ≤ T ↔
        IntermediateField.adjoin K (range z) ≤ T.restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff,IntermediateField.adjoin_le_iff]
    rfl
  rw [he,he,h]

theorem same_increments {ord s : ι → ℕ} (hy : Increments K y ord s) :
    Increments K x ord s := by
  intro i
  unfold previous
  rw [same_rows h,same_row_over h]
  exact hy i

end Rows

end
end BinomialPowerSums.CompanionJets
