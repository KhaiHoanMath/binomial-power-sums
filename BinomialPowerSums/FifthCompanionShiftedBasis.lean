import BinomialPowerSums.FifthCompanionShift
import BinomialPowerSums.FifthCompanionRepresentativeJets

/-!
# Independently shifted fifth-power companion bases

For an arbitrary rational basis of the ordinary fifth-power recurrence
space, four consecutive derivatives of each representative form a
twelve-element transcendence basis of the complete derivative field.
The starting order is chosen independently for each of the three rows.
These coordinates generate the field rationally. The proof uses affine
cyclic recovery for the inhomogeneous companions, so it includes all
finite changes of representatives.
-/

namespace BinomialPowerSums.FifthCompanionShiftedBasis

open CompanionJets Companions FifthCompanionRepresentatives FifthCompanionShift
open Set Filter FactorCriterion
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "S" => Label.solutions (Label.ordinary 2)

local instance (U : Fin 3 → ℕ → ℚ) : Algebra K (field U) :=
  (field U).toSubalgebra.algebra
local instance (U : Fin 3 → ℕ → ℚ) : _root_.Module K (field U) :=
  @Algebra.toModule K (field U) _ _ inferInstance
local instance : Algebra K (FractionRing (MvPolynomial (Fin 3 × Fin 4) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin 3 × Fin 4) K)

/-- Four jets from each representative, with an independently chosen
starting derivative order in each row. -/
def tuple (U : Fin 3 → ℕ → ℚ) (k : Fin 3 → ℕ) (p : Fin 3 × Fin 4) : field U :=
  ⟨jet (U p.1) (k p.1+p.2.val),
    IntermediateField.subset_adjoin K _ ⟨(p.1,k p.1+p.2.val),rfl⟩⟩

section Basis

variable (B : _root_.Module.Basis (Fin 3) ℚ S) (U : Fin 3 → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val)
include B hU

private theorem representative_mem (i : Fin 3) : (U i : SequenceGerm) ∈ S := by
  rw [hU]
  exact (B i).property

private theorem representative_nonzero (i : Fin 3) : ¬∀ᶠ n in atTop, U i n = 0 := by
  intro h
  have hz : (U i : SequenceGerm) = 0 := Germ.coe_eq.mpr h
  exact B.ne_zero i (Subtype.ext ((hU i).symm.trans hz))

/-- Every derivative lies in the algebra of the twelve shifted jets;
the three starting orders are independent. -/
theorem jet_mem_algebra (k : Fin 3 → ℕ) (i : Fin 3) (n : ℕ) :
    jet (U i) n ∈ Algebra.adjoin K
      (range fun p : Fin 3 × Fin 4 => jet (U p.1) (k p.1+p.2.val)) := by
  apply Algebra.adjoin_mono ?_
    (jet_mem_shifted_algebra (U i) (representative_mem B U hU i)
      (representative_nonzero B U hU i) (k i) n)
  rintro _ ⟨j,rfl⟩
  exact ⟨(i,j),rfl⟩

/-- The twelve shifted actual Laurent-series jets are independent. -/
theorem twelve_independent (k : Fin 3 → ℕ) :
    AlgebraicIndependent K
      (fun p : Fin 3 × Fin 4 => jet (U p.1) (k p.1+p.2.val)) := by
  apply independent_of_mem_adjoin (twelve_jets_independent B U hU)
  intro p
  exact jet_mem_algebra B U hU k p.1 p.2.val

/-- The shifted jets rationally generate all derivatives of all three
representatives, at every choice of starting orders. -/
theorem twelve_generate (k : Fin 3 → ℕ) :
    IntermediateField.adjoin K
      (range fun p : Fin 3 × Fin 4 => jet (U p.1) (k p.1+p.2.val)) = field U := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact (tuple U k p).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    exact Algebra.adjoin_le (fun _ h => IntermediateField.subset_adjoin K _ h)
      (jet_mem_algebra B U hU k i n)

theorem tuple_independent (k : Fin 3 → ℕ) : AlgebraicIndependent K (tuple U k) :=
  AlgebraicIndependent.of_comp (field U).val (twelve_independent B U hU k)

theorem tuple_generates (k : Fin 3 → ℕ) :
    IntermediateField.adjoin K (range (tuple U k)) = ⊤ := by
  apply (field U).lift_injective
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
  exact twelve_generate B U hU k

/-- The complete fifth-power field has this prescribed shifted basis
for every rational basis and every finite-prefix choice of representatives. -/
theorem transcendenceBasis (k : Fin 3 → ℕ) : IsTranscendenceBasis K (tuple U k) := by
  apply (tuple_independent B U hU k).isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin K (range (tuple U k)) := by
    rw [tuple_generates B U hU k]
    trivial
  exact isAlgebraic_algebraMap (A := field U)
    (⟨x,hx⟩ : IntermediateField.adjoin K (range (tuple U k)))

/-- A rational-field presentation using the actual independently
shifted derivatives as its twelve coordinates. -/
def rationalEquiv (k : Fin 3 → ℕ) :
    FractionRing (MvPolynomial (Fin 3 × Fin 4) K) ≃ₐ[K] field U := by
  let T := IntermediateField.adjoin K
    (range fun p : Fin 3 × Fin 4 => jet (U p.1) (k p.1+p.2.val))
  let : Algebra K T := T.toSubalgebra.algebra
  exact (twelve_independent B U hU k).aevalEquivField.trans
    (IntermediateField.equivOfEq (twelve_generate B U hU k))

private theorem previous_eq (ord : Fin 3 → ℕ) (i : Fin 3) :
    previous K (fun j => jet (U j)) ord i =
      IntermediateField.adjoin K
        ((fun p : Fin 3 × Fin 4 => jet (U p.1) p.2.val) ''
          {p | ord p.1 < ord i}) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,hj,n,rfl⟩
    have h := jet_mem_shifted_algebra (U j) (representative_mem B U hU j)
      (representative_nonzero B U hU j) 0 n
    simp only [Nat.zero_add] at h
    apply Algebra.adjoin_le ?_ h
    rintro _ ⟨k,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨(j,k),hj,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨p.1,hp,p.2.val,rfl⟩

/-- For every ordering of an arbitrary rational basis, each four-jet
block stays independent over all derivatives of the preceding rows. -/
theorem independent_over_previous (ord : Fin 3 → ℕ) (i : Fin 3) :
    AlgebraicIndependent (previous K (fun j => jet (U j)) ord i)
      (fun k : Fin 4 => jet (U i) k.val) := by
  rw [previous_eq B U hU ord i]
  let a : Set (Fin 3 × Fin 4) := {p | ord p.1 < ord i}
  let b : Set (Fin 3 × Fin 4) := {p | p.1 = i}
  have hd : Disjoint a b := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    change ord p.1 < ord i at hp
    change p.1 = i at hq
    rw [hq] at hp
    exact (Nat.lt_irrefl _ hp)
  have hh := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    ((twelve_jets_independent B U hU).adjoin_of_disjoint hd)
  let e : Fin 4 → b := fun k => ⟨(i,k),rfl⟩
  have he : Function.Injective e := by
    intro j k h
    exact congrArg (fun p : b => p.val.2) h
  exact hh.comp e he

/-- Every rational basis representative contributes exactly four to
the relative transcendence degree, in every ordering. -/
theorem increments (ord : Fin 3 → ℕ) :
    Increments K (fun j => jet (U j)) ord (fun _ => 4) := by
  intro i
  let E := previous K (fun j => jet (U j)) ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L := .of_algebraMap_eq fun _ => rfl
  let F := IntermediateField.adjoin E (range (jet (U i)))
  let v (k : Fin 4) : F :=
    ⟨jet (U i) k.val,IntermediateField.subset_adjoin E _ ⟨k.val,rfl⟩⟩
  have hv : AlgebraicIndependent E v :=
    AlgebraicIndependent.of_comp F.val (independent_over_previous B U hU ord i)
  have hg : IntermediateField.adjoin E (range v) = ⊤ := by
    apply F.lift_injective
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨k,rfl⟩
      exact (v k).property
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨n,rfl⟩
      let T := IntermediateField.adjoin E (range fun k : Fin 4 => jet (U i) k.val)
      have hle : Algebra.adjoin K (range fun k : Fin 4 => jet (U i) k.val) ≤
          (T.restrictScalars K).toSubalgebra := by
        apply Algebra.adjoin_le
        intro x hx
        exact IntermediateField.subset_adjoin E _ hx
      have h := jet_mem_shifted_algebra (U i) (representative_mem B U hU i)
        (representative_nonzero B U hU i) 0 n
      simp only [Nat.zero_add] at h
      exact hle h
  have hb : IsTranscendenceBasis E v := by
    apply hv.isTranscendenceBasis_iff_isAlgebraic.mpr
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin E (range v) := by rw [hg]; trivial
    exact isAlgebraic_algebraMap (A := F)
      (⟨x,hx⟩ : IntermediateField.adjoin E (range v))
  simpa using hb.cardinalMk_eq_trdeg.symm

end Basis

end
end BinomialPowerSums.FifthCompanionShiftedBasis
