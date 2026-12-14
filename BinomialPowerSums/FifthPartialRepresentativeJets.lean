import BinomialPowerSums.FifthCompanionShiftedJets
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Derivative fields of arbitrary independent fifth-power solution families

Every finite rationally independent family of fifth-power solution germs
has four independent derivative coordinates per member. Each four-jet
block may start at its own arbitrary order. These coordinates rationally
generate the complete derivative field, whose transcendence degree is
four times the number of germs. Arbitrary rational representatives and
finite changes to their coefficients are allowed.

The family need not be a complete basis: in particular every nonzero
rational fifth-power solution has a rational derivative field of
transcendence degree four.
-/

namespace BinomialPowerSums.FifthPartialRepresentatives

open CompanionJets FifthCompanionShifted AperySpace Filter Set
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "S" => Label.solutions (Label.ordinary 2)

theorem solutions_finrank : _root_.Module.finrank ℚ S = 3 := by
  have hp : _root_.Module.finrank ℚ (periodSpace 3) = 3 := by
    rw [periodSpace,finrank_span_eq_card
      (evenPowers_linearIndependent Real.transcendental_pi 3)]
    simp
  exact (ordinaryLimitEquiv 4 3).finrank_eq.trans hp

local instance solutionFinite : FiniteDimensional ℚ S :=
  FiniteDimensional.of_finrank_pos (by rw [solutions_finrank]; decide)

/-- Complete any independent family of actual solution germs to a
three-element rational basis, retaining the original indexed vectors. -/
theorem extend_to_basis {ι : Type*} (x : ι → S) (hx : LinearIndependent ℚ x) :
    ∃ (B : _root_.Module.Basis (Fin 3) ℚ S) (e : ι → Fin 3),
      Function.Injective e ∧ ∀ i, B (e i) = x i := by
  classical
  let hs := hx.linearIndepOn_id
  let J := hs.extend (Set.subset_univ _)
  let C : _root_.Module.Basis J ℚ S := _root_.Module.Basis.extend hs
  let : Finite J := _root_.Module.Finite.finite_basis C
  let : Fintype J := Fintype.ofFinite J
  have hc : Fintype.card J = 3 :=
    (_root_.Module.finrank_eq_card_basis C).symm.trans solutions_finrank
  let q : J ≃ Fin 3 := Fintype.equivFinOfCardEq hc
  let j (i : ι) : J := ⟨x i,hs.subset_extend (Set.subset_univ _) (Set.mem_range_self i)⟩
  refine ⟨C.reindex q,fun i => q (j i),?_,?_⟩
  · intro i k hik
    exact hx.injective (congrArg Subtype.val (q.injective hik))
  · intro i
    simp only [_root_.Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    exact _root_.Module.Basis.extend_apply_self hs (j i)

section Family

variable {ι : Type*} [Fintype ι] (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ S)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm)))
include hU hi

/-- The first four derivatives of each member of any rationally
independent family of fifth-power solution germs are jointly independent. -/
theorem initial_jets_independent :
    AlgebraicIndependent K (fun p : ι × Fin 4 => jet (U p.1) p.2.val) := by
  let x (i : ι) : S := ⟨(U i : SequenceGerm),hU i⟩
  have hx : LinearIndependent ℚ x := LinearIndependent.of_comp (S).subtype hi
  obtain ⟨B,e,he,hB⟩ := extend_to_basis x hx
  have rep (i : Fin 3) : ∃ u : ℕ → ℚ, (u : SequenceGerm) = (B i).val := by
    induction (B i).val using Germ.inductionOn with
    | _ u => exact ⟨u,rfl⟩
  choose V hV using rep
  have heprod : Function.Injective (fun p : ι × Fin 4 => (e p.1,p.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    exact Prod.ext (he (congrArg (fun q : Fin 3 × Fin 4 => q.1) h))
      (congrArg (fun q : Fin 3 × Fin 4 => q.2) h)
  have hv := (FifthCompanionRepresentatives.twelve_jets_independent B V hV).comp
    (fun p : ι × Fin 4 => (e p.1,p.2)) heprod
  apply jets_independent_of_germ_span (fun i => V (e i)) U 4 hv
  intro i
  have hg : (V (e i) : SequenceGerm) = (U i : SequenceGerm) :=
    (hV (e i)).trans (congrArg Subtype.val (hB i))
  rw [hg]
  exact Submodule.subset_span (Set.mem_range_self i)

omit hU [Fintype ι] in
private theorem representative_nonzero (i : ι) : ¬∀ᶠ n in atTop, U i n = 0 := by
  intro h
  exact hi.ne_zero i (Germ.coe_eq.mpr h)

/-- Each independent solution may use its own starting derivative order. -/
theorem shifted_jets_independent (k : ι → ℕ) :
    AlgebraicIndependent K (fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val)) :=
  shifted_blocks_independent U hU (representative_nonzero U hi)
    (initial_jets_independent U hU hi) k

/-- The complete derivative field of the selected representatives. -/
def field : IntermediateField K L :=
  IntermediateField.adjoin K (range fun p : ι × ℕ => jet (U p.1) p.2)

local instance : Algebra K (field U) := (field U).toSubalgebra.algebra

local instance : Algebra K (FractionRing (MvPolynomial (ι × Fin 4) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (ι × Fin 4) K)

def shiftedTuple (k : ι → ℕ) (p : ι × Fin 4) : field U :=
  ⟨jet (U p.1) (k p.1+p.2.val),
    IntermediateField.subset_adjoin K _ ⟨(p.1,k p.1+p.2.val),rfl⟩⟩

omit [Fintype ι] in
/-- Four consecutive derivatives of every selected solution rationally
generate all derivatives of that whole family. -/
theorem shifted_jets_generate (k : ι → ℕ) :
    IntermediateField.adjoin K (range fun p : ι × Fin 4 =>
      jet (U p.1) (k p.1+p.2.val)) = field U := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact (shiftedTuple U k p).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    apply IntermediateField.adjoin.mono K _ _ (show
      range (fun j : Fin 4 => jet (U i) (k i+j.val)) ⊆
      range (fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val)) from ?_)
      (jet_mem_shifted (U i) (hU i) (representative_nonzero U hi i) (k i) n)
    rintro _ ⟨j,rfl⟩
    exact ⟨(i,j),rfl⟩

omit [Fintype ι] in
theorem shiftedTuple_generates (k : ι → ℕ) :
    IntermediateField.adjoin K (range (shiftedTuple U k)) = ⊤ := by
  apply (field U).lift_injective
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← range_comp]
  exact shifted_jets_generate U hU hi k

/-- Every independently shifted four-jet family is a transcendence
basis of the complete differential field of those representatives. -/
theorem shiftedTuple_transcendenceBasis (k : ι → ℕ) :
    IsTranscendenceBasis K (shiftedTuple U k) := by
  have hx : AlgebraicIndependent K (shiftedTuple U k) :=
    AlgebraicIndependent.of_comp (field U).val (shifted_jets_independent U hU hi k)
  apply hx.isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hm : x ∈ IntermediateField.adjoin K (range (shiftedTuple U k)) := by
    rw [shiftedTuple_generates U hU hi]
    trivial
  exact isAlgebraic_algebraMap (A := field U)
    (⟨x,hm⟩ : IntermediateField.adjoin K (range (shiftedTuple U k)))

/-- Four transcendental degrees per rationally independent solution germ. -/
theorem trdeg_eq_four_mul_card :
    Algebra.trdeg K (field U) = ↑(4*Fintype.card ι) := by
  simpa only [Cardinal.mk_fintype,Fintype.card_prod,Fintype.card_fin,
    Cardinal.lift_natCast,Cardinal.lift_eq_nat_iff,mul_comm] using
    (shiftedTuple_transcendenceBasis U hU hi (fun _ => 0)).lift_cardinalMk_eq_trdeg.symm

/-- The specified shifted derivatives are rational coordinates, rather
than merely a transcendence basis with a possible algebraic extension. -/
def rationalEquiv (k : ι → ℕ) :
    FractionRing (MvPolynomial (ι × Fin 4) K) ≃ₐ[K] field U := by
  let T := IntermediateField.adjoin K (range fun p : ι × Fin 4 =>
    jet (U p.1) (k p.1+p.2.val))
  let : Algebra K T := T.toSubalgebra.algebra
  let : Algebra K (field U) := (field U).toSubalgebra.algebra
  let e : FractionRing (MvPolynomial (ι × Fin 4) K) ≃ₐ[K] T :=
    (shifted_jets_independent U hU hi k).aevalEquivField
  exact e.trans (IntermediateField.equivOfEq (shifted_jets_generate U hU hi k))

end Family

end
end BinomialPowerSums.FifthPartialRepresentatives
