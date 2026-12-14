import BinomialPowerSums.FifthDerivativeTranscendenceBasis
import BinomialPowerSums.OrdinaryJetLengths

/-!
# Initial jet blocks for all three fifth-power companions

The fifth-power seed contributes exactly four degrees, and each subsequent
companion contributes at least two over the full derivative fields of the
preceding companions. Thus the blocks of lengths `(4,2,2)` are jointly
independent and the complete fifth-power companion field has transcendence
degree between eight and twelve. The first four jets of each companion
rationally generate the complete field.

The upper endpoint twelve and the two remaining length-four assertions
are not claimed here.
-/

namespace BinomialPowerSums.CompanionJets

open scoped LaurentSeries RatFunc
noncomputable section

/-- An independent initial block bounds the actual relative degree,
with no restriction on the selected label set or its ordering. -/
theorem nat_le_relativeDepth_of_independent {t : Set Label}
    {o : CompanionIndex t → ℕ} {i : CompanionIndex t} {n : ℕ}
    (h : AlgebraicIndependent (previous (RatFunc ℂ) derivatives o i)
      (fun k : Fin n => derivatives i k.val)) :
    n ≤ relativeDepth o i := by
  let E := previous (RatFunc ℂ) derivatives o i
  let T := IntermediateField.adjoin E (Set.range (derivatives i))
  let y (k : Fin n) : T := ⟨derivatives i k.val,
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  have hi : AlgebraicIndependent E y := AlgebraicIndependent.of_comp T.val h
  have ht := hi.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at ht
  have hle := ht.trans_eq (relativeDepth_increments o i)
  exact_mod_cast hle

end
end BinomialPowerSums.CompanionJets

namespace BinomialPowerSums.FifthCompanionJets

open CompanionJets
open scoped LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 2000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

abbrev labels : Set Label := {Label.ordinary 2}
abbrev Field := jetField labels

local instance fifthFieldBaseAlgebra : Algebra K Field := Field.toSubalgebra.algebra
local instance fifthFieldBaseModule : _root_.Module K Field :=
  @Algebra.toModule K Field _ _ fifthFieldBaseAlgebra
local instance fifthBottomBaseAlgebra : Algebra K (⊥ : IntermediateField K L) :=
  (⊥ : IntermediateField K L).toSubalgebra.algebra
local instance fifthBottomBaseModule : _root_.Module K (⊥ : IntermediateField K L) :=
  @Algebra.toModule K (⊥ : IntermediateField K L) _ _ fifthBottomBaseAlgebra
local instance fifthBottomTower : IsScalarTower K (⊥ : IntermediateField K L) L :=
  IntermediateField.isScalarTower_mid' _

/-- The canonical fifth-power companion of index `j`. -/
def row (j : Fin 3) : CompanionIndex labels :=
  ⟨⟨Label.ordinary 2,Set.mem_singleton _⟩,j⟩

local instance fifthRowsNonempty : Nonempty (CompanionIndex labels) := ⟨row 0⟩

@[simp] theorem row_derivatives (j : Fin 3) (k : ℕ) :
    derivatives (row j) k = jet (Companions.ordinaryCompanion 5 j.val) k := rfl

theorem row_surjective : Function.Surjective row := by
  rintro ⟨⟨f,hf⟩,j⟩
  have he : f = Label.ordinary 2 := hf
  subst f
  exact ⟨j,rfl⟩

theorem row_injective : Function.Injective row := by
  intro i j h
  exact Fin.ext (congrArg (fun a : CompanionIndex labels => a.2.val) h)

def rowEquiv : Fin 3 ≃ CompanionIndex labels :=
  Equiv.ofBijective row ⟨row_injective,row_surjective⟩

private theorem seed_previous :
    previous K derivatives singletonOrder (row 0) = ⊥ := by
  unfold previous
  have he : rows derivatives {i : CompanionIndex labels |
      singletonOrder i < singletonOrder (row 0)} = ∅ := by
    ext z
    simp [rows,singletonOrder,row]
  rw [he,IntermediateField.adjoin_empty]

/-- In increasing companion order the complete seed derivative field
contributes exactly four transcendental degrees. -/
theorem seed_relativeDepth : relativeDepth singletonOrder (row 0) = 4 := by
  apply Nat.le_antisymm
  · exact relativeDepth_le singletonOrder (row 0)
  · apply nat_le_relativeDepth_of_independent
    rw [seed_previous]
    have h : AlgebraicIndependent K
        (fun i : Fin 4 => derivatives (row 0) i.val) := by
      simpa only [FifthComplex.complexJet_eq_seedJet,
        row,derivatives,Label.companion,Label.seedIndex,Fin.val_zero] using
        FifthSolutionField.four_seed_jets
    exact h.extendScalars (⊥ : IntermediateField K L)

/-- The proven independent block length at each canonical companion. -/
def lowerLength (j : Fin 3) : ℕ := if j = 0 then 4 else 2

theorem lowerLength_le (j : Fin 3) :
    lowerLength j ≤ relativeDepth singletonOrder (row j) := by
  by_cases h : j = 0
  · subst j
    simp [lowerLength,seed_relativeDepth]
  · simpa only [lowerLength,if_neg h] using ordinary_lengths_ge_two (row j)

/-- The seed's first four jets and the first two jets of each positive
companion, all in the same complete derivative field. -/
def lowerTuple (a : Σ j : Fin 3, Fin (lowerLength j)) : Field :=
  ⟨derivatives (row a.1) a.2.val,
    IntermediateField.subset_adjoin K _ ⟨row a.1,Set.mem_univ _,a.2.val,rfl⟩⟩

/-- Eight specified initial derivatives are jointly independent. -/
theorem lowerTuple_independent : AlgebraicIndependent K lowerTuple := by
  let e (a : Σ j : Fin 3, Fin (lowerLength j)) :
      Σ i : CompanionIndex labels, Fin (relativeDepth singletonOrder i) :=
    ⟨row a.1,⟨a.2.val,a.2.isLt.trans_le (lowerLength_le a.1)⟩⟩
  have hi : Function.Injective e := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ h
    have hj := row_injective (congrArg Sigma.fst h)
    change j = j' at hj
    subst j'
    have hk := congrArg (fun a : Σ i : CompanionIndex labels,
      Fin (relativeDepth singletonOrder i) => a.2.val) h
    exact congrArg (Sigma.mk j) (Fin.ext hk)
  exact (singleton_relative_basis (Label.ordinary 2)).1.comp e hi

theorem lowerTuple_card : Fintype.card (Σ j : Fin 3, Fin (lowerLength j)) = 8 := by
  rw [Fintype.card_sigma]
  norm_num [Fin.sum_univ_succ,lowerLength]

/-- The full derivative field of all fifth-power companions has
transcendence degree at least eight. -/
theorem eight_le_trdeg : (8 : Cardinal) ≤ Algebra.trdeg K Field := by
  have h := lowerTuple_independent.cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype,lowerTuple_card] at h
  exact h

/-- The common fourth-order inhomogeneous equation bounds the full
fifth-power companion field by twelve. -/
theorem trdeg_le_twelve : Algebra.trdeg K Field ≤ 12 := by
  simpa only [Label.width,Label.order,Nat.reduceAdd,Nat.reduceDiv,Nat.reducePow,
    Nat.reduceMul,Nat.cast_ofNat] using (singleton_jetField_bounds (Label.ordinary 2)).2

/-- The twelve candidate jets, four for each canonical companion. -/
def candidateTuple (a : Fin 3 × Fin 4) : Field :=
  ⟨derivatives (row a.1) a.2.val,
    IntermediateField.subset_adjoin K _ ⟨row a.1,Set.mem_univ _,a.2.val,rfl⟩⟩

/-- The twelve candidate jets already generate the entire differential
field rationally; independence of all twelve is the remaining issue. -/
theorem candidateTuple_generates :
    IntermediateField.adjoin K (Set.range candidateTuple) = ⊤ := by
  rw [← boundedJets_generate labels]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨j,k⟩,rfl⟩
    exact ⟨⟨(row j).1,(row j).2,k⟩,rfl⟩
  · rintro ⟨⟨f,j,k⟩,rfl⟩
    have hf : f.val = Label.ordinary 2 := f.property
    rcases f with ⟨f,hf'⟩
    dsimp only at hf
    subst f
    exact ⟨(j,k),rfl⟩

end
end BinomialPowerSums.FifthCompanionJets
