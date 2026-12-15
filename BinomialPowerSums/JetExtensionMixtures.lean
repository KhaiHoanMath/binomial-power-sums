import BinomialPowerSums.JetExtensionRelative

/-!
# Successive transcendence degrees for mixtures of four recurrence spaces

The observation in each row is one sum of four arbitrary representatives.
The four germ ranks are computed on projections, so a single observation
can contribute several independent blocks. The degree loss of one occurs
exactly when the quartic projection contains the seed. Repetition,
linear dependence, and changes in finitely many coefficients are allowed.
-/

namespace BinomialPowerSums.JetExtension.Mixtures

open CompanionJets Set RationalGermDerivativeFields ThreeFamilyDerivativeFields
open QuarticRepresentativeDerivativeFields
open scoped RatFunc LaurentSeries Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 15000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "C" => Label.solutions (Label.ordinary 0)
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "D" => Label.solutions (Label.alternating 0)
local notation "F5" => Label.solutions (Label.ordinary 2)
local notation "Q" => jetField QuarticJet.triple

local instance fourMixtureAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra
local instance fourMixtureCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {ι : Type} (U W Z Y : ι → ℕ → ℚ)
  (hU : ∀ i, (U i : SequenceGerm) ∈ C)
  (hW : ∀ i, (W i : SequenceGerm) ∈ V)
  (hZ : ∀ i, (Z i : SequenceGerm) ∈ D)
  (hY : ∀ i, (Y i : SequenceGerm) ∈ F5)

include hU hW hZ hY in
theorem separate_fields : field (U+W+Z+Y) = field Y ⊔ field (collection U W Z) := by
  let g : Fin 4 → Label := ![.ordinary 0,.ordinary 1,.alternating 0,.ordinary 2]
  let A : Fin 4 → ι → ℕ → ℚ := ![U,W,Z,Y]
  have hg : Function.Injective g := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [g] at *
  have hA (j : Fin 4) (i : ι) : (A j i : SequenceGerm) ∈ (g j).solutions := by
    fin_cases j
    · exact hU i
    · exact hW i
    · exact hZ i
    · exact hY i
  have he : U+W+Z+Y = fun i => ∑ j, A j i := by
    funext i
    rw [Fin.sum_univ_four]
    rfl
  rw [he,SeedMixture.field_eq_iSup g hg A hA,collection,field_sum,field_sum]
  apply le_antisymm
  · apply iSup_le
    intro j
    fin_cases j
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_left.trans (le_sup_right.trans le_sup_right)
    · exact le_sup_right.trans (le_sup_right.trans le_sup_right)
    · exact le_sup_left
  · exact sup_le (le_iSup (fun j => field (A j)) 3)
      (sup_le (le_iSup (fun j => field (A j)) 0)
        (sup_le (le_iSup (fun j => field (A j)) 1) (le_iSup (fun j => field (A j)) 2)))

def totalDegree := degree U W Z + 4*germRank Y

section
variable [Fintype ι]

include hU hW hZ in
theorem earlier_le : field (collection U W Z) ≤ Q := by
  rw [collection,field_sum,← CubicRepresentativeDerivativeFields.joint_field]
  apply sup_le_sup _ (quarticDixon_contains W Z hW hZ)
  apply field_le_of_germSpan_le
  rw [CubicRepresentativeDerivativeFields.canonical_span]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hU i)

include hU hW hZ hY

theorem coordinates : HasCoordinates (field (U+W+Z+Y)) (totalDegree U W Z Y) := by
  obtain ⟨x,hx,hx'⟩ := ThreeFamilyDerivativeFields.family_coordinates U W Z hU hW hZ
  obtain ⟨y,hy,hy'⟩ := fifth_coordinates_over Y hY 0
  have hm (i : Fin (degree U W Z)) : x i ∈ Q := by
    apply earlier_le U W Z hU hW hZ
    rw [← hx']
    exact IntermediateField.subset_adjoin K _ (mem_range_self i)
  rw [separate_fields U W Z Y hU hW hZ hY]
  exact coordinates_union_of_relative (R := K) (A := L)
    Q (field (collection U W Z)) (field Y) x y hx hy hm hx' hy'

theorem trdeg : Algebra.trdeg K (field (U+W+Z+Y)) = totalDegree U W Z Y :=
  (coordinates U W Z Y hU hW hZ hY).trdeg

theorem rank_formula : Algebra.trdeg K (field (U+W+Z+Y)) = ↑(2*germRank U +
    (3*germRank W - if (seed : SequenceGerm) ∈ germSpan W then 1 else 0) +
      (if germSpan Z = ⊥ then 0 else 2) + 4*germRank Y) := by
  rw [trdeg U W Z Y hU hW hZ hY,totalDegree,degree_eq_rank_formula U W Z hW]

end

def projectedDegree (s : Set ι) :=
  totalDegree (subfamily U s) (subfamily W s) (subfamily Z s) (subfamily Y s)

include hU hW hZ hY

theorem prefix_trdeg (s : Set ι) [Fintype s] :
    Algebra.trdeg K (field (subfamily (U+W+Z+Y) s)) = projectedDegree U W Z Y s :=
  trdeg _ _ _ _ (fun i => hU i.val) (fun i => hW i.val) (fun i => hZ i.val) (fun i => hY i.val)

variable (ord : ι → ℕ) (hi : Function.Injective ord)

def length (i : ι) := projectedDegree U W Z Y {j | ord j ≤ ord i} - projectedDegree U W Z Y {j | ord j < ord i}

include hi

theorem exact_increments :
    Increments K (fun i => jet ((U+W+Z+Y) i)) ord (length U W Z Y ord) := by
  intro i
  let : Fintype {j | ord j < ord i} := Fintype.ofInjective
    (fun j : {j | ord j < ord i} => (⟨ord j.val,j.prop⟩ : Fin (ord i)))
    (fun _ _ h => Subtype.ext (hi (congrArg Fin.val h)))
  let : Fintype {j | ord j ≤ ord i} := Fintype.ofInjective
    (fun j : {j | ord j ≤ ord i} => (⟨ord j.val,Nat.lt_succ_of_le j.prop⟩ : Fin (ord i+1)))
    (fun _ _ h => Subtype.ext (hi (congrArg Fin.val h)))
  let E := previous K (fun j => jet ((U+W+Z+Y) j)) ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet ((U+W+Z+Y) i)))
  have hE : Algebra.trdeg K E = projectedDegree U W Z Y {j | ord j < ord i} := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet ((U+W+Z+Y) j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact prefix_trdeg U W Z Y hU hW hZ hY _
  have he : T.restrictScalars K = field (subfamily (U+W+Z+Y) {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows (U+W+Z+Y) ord hi i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) =
      projectedDegree U W Z Y {j | ord j ≤ ord i} := by
    rw [he]
    exact prefix_trdeg U W Z Y hU hW hZ hY _
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

/-- A transcendence basis made entirely of initial derivatives of the
observed sums. The index set can be infinite. Repetitions and arbitrary
finite initial changes are allowed. -/
theorem transcendence_basis :
    IsTranscendenceBasis K (initialTuple K (fun i => jet ((U+W+Z+Y) i)) (length U W Z Y ord)) :=
  CompanionJets.Increments.enumerated_basis («K» := K) («L» := L)
    (y := fun i => jet ((U+W+Z+Y) i)) (ord := ord) (s := length U W Z Y ord) («D» := laurentD)
    (exact_increments U W Z Y hU hW hZ hY ord hi) hi stable_ratfunc
    (fun i k => laurentD_jet ((U+W+Z+Y) i) k)

theorem independent_jets :
    AlgebraicIndependent K (fun p : Σ i, Fin (length U W Z Y ord i) =>
      jet ((U+W+Z+Y) p.1) p.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := fun i => jet ((U+W+Z+Y) i)) (ord := ord) (s := length U W Z Y ord) («D» := laurentD)
    (exact_increments U W Z Y hU hW hZ hY ord hi) hi stable_ratfunc
    (fun i k => laurentD_jet ((U+W+Z+Y) i) k)

end
end BinomialPowerSums.JetExtension.Mixtures
