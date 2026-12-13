import BinomialPowerSums.AlgebraicSelection
import BinomialPowerSums.CoincidentEveryIndex
import BinomialPowerSums.CoincidentAlternatingEveryIndex

/-! # Simultaneous selected companions at every positive index

The family and the positive index are prescribed. Exponents are selected
from the checked infinite candidate families, within their recurrence ranges.
-/
namespace BinomialPowerSums.Coincident.AllIndices
open Filter PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- False is ordinary, true is alternating; the index is the second entry plus one. -/
abbrev Slot := Bool × ℕ

def index (l : Slot) : ℕ := l.2+1

def candidateExponent (l : Slot) (i : ℕ) : ℕ :=
  if l.1 then AlternatingEveryIndex.exponents (index l) i
  else EveryIndex.exponents (index l) i

def row (l : Slot) (r : ℕ) : LaurentSeries ℂ :=
  if l.1 then series (alternatingCompanion r (index l))
  else series (ordinaryCompanion r (index l))

def candidate (l : Slot) (i : ℕ) : LaurentSeries ℂ := row l (candidateExponent l i)

def Admissible (l : Slot) (r : ℕ) : Prop :=
  3 ≤ r ∧ if l.1 then index l < r/2 else index l < (r+1)/2

theorem candidateExponent_strictMono (l : Slot) : StrictMono (candidateExponent l) := by
  rcases l with ⟨b,j⟩
  cases b
  · exact EveryIndex.exponents_strictMono (j+1)
  · exact AlternatingEveryIndex.exponents_strictMono (j+1)

theorem candidate_admissible (l : Slot) (i : ℕ) : Admissible l (candidateExponent l i) := by
  rcases l with ⟨b,j⟩
  cases b
  · constructor
    · exact (by decide : 3 ≤ 5).trans (EveryIndex.exponents_ge_five (j+1) i)
    · exact EveryIndex.in_recurrence_range (j+1) i
  · constructor
    · have h := AlternatingEveryIndex.exponents_bound (j+1) i
      change 3 ≤ AlternatingEveryIndex.exponents (j+1) i
      omega
    · exact AlternatingEveryIndex.in_recurrence_range (j+1) i

theorem candidate_independent (l : Slot) : AlgebraicIndependent (field seeds) (candidate l) := by
  rcases l with ⟨b,j⟩
  cases b
  · exact EveryIndex.ordinary_over_all_seed_derivatives (j+1) (by omega)
  · exact AlternatingEveryIndex.alternating_over_all_seed_derivatives (j+1) (by omega)

private theorem exists_raw_selection :
    ∃ pick : Slot × ℕ → ℕ, AlgebraicIndependent (field seeds)
      (fun p => candidate p.1 (pick p)) :=
  AlgebraicSelection.exists_selected_independent (K := field seeds)
    (fun p : Slot × ℕ => candidate p.1) (fun p => candidate_independent p.1)

private def rawChoice : Slot × ℕ → ℕ := exists_raw_selection.choose

private def rawExponent (l : Slot) (i : ℕ) : ℕ := candidateExponent l (rawChoice (l,i))

private def rawRows (p : Slot × ℕ) : LaurentSeries ℂ := row p.1 (rawExponent p.1 p.2)

private theorem rawRows_independent : AlgebraicIndependent (field seeds) rawRows :=
  exists_raw_selection.choose_spec

private theorem rawExponent_injective (l : Slot) : Function.Injective (rawExponent l) := by
  intro i j hij
  have h : rawRows (l,i)=rawRows (l,j) := by
    change row l (rawExponent l i)=row l (rawExponent l j)
    rw [hij]
  exact congrArg Prod.snd (rawRows_independent.injective h)

private theorem exists_monotone (l : Slot) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (rawExponent l ∘ φ) :=
  strictMono_subseq_of_tendsto_atTop (rawExponent_injective l).nat_tendsto_atTop

private def subsequence (l : Slot) : ℕ → ℕ := (exists_monotone l).choose

private theorem subsequence_strictMono (l : Slot) : StrictMono (subsequence l) :=
  (exists_monotone l).choose_spec.1

/-- One simultaneous choice of actual exponents for both families,
every positive index, and infinitely many companions at each index. -/
def exponents (l : Slot) (i : ℕ) : ℕ := rawExponent l (subsequence l i)

theorem exponents_strictMono (l : Slot) : StrictMono (exponents l) :=
  (exists_monotone l).choose_spec.2

theorem exponents_admissible (l : Slot) (i : ℕ) : Admissible l (exponents l i) :=
  candidate_admissible l (rawChoice (l,subsequence l i))

def selectedRows (p : Slot × ℕ) : LaurentSeries ℂ := row p.1 (exponents p.1 p.2)

/-- Both families at all positive indices simultaneously, with infinite
coincident multiplicity at each index, over all seed derivatives. -/
theorem all_companions_over_all_seed_derivatives :
    AlgebraicIndependent (field seeds) selectedRows := by
  apply rawRows_independent.comp (fun p : Slot × ℕ => (p.1,subsequence p.1 p.2))
  rintro ⟨l,i⟩ ⟨m,j⟩ h
  have hl : l=m := congrArg Prod.fst h
  subst m
  have hi : i=j := (subsequence_strictMono l).injective (congrArg Prod.snd h)
  subst j
  rfl

/-- Every finite prescribed collision pattern has actual admissible
exponents whose companions are jointly independent. -/
theorem arbitrary_finite_pattern (N : ℕ) (labels : Fin N → Slot) :
    ∃ e : Fin N → ℕ, (∀ i, Admissible (labels i) (e i)) ∧
      AlgebraicIndependent (field seeds) (fun i => row (labels i) (e i)) := by
  refine ⟨fun i => exponents (labels i) i.val,fun i => exponents_admissible (labels i) i.val,?_⟩
  exact all_companions_over_all_seed_derivatives.comp
    (fun i : Fin N => (labels i,i.val)) (fun i j h => Fin.ext (congrArg Prod.snd h))

def withSeeds : (Slot × ℕ) ⊕ Label → LaurentSeries ℂ :=
  Sum.elim selectedRows (fun f => series (f.companion f.seedIndex))

/-- Every ordinary and alternating seed value together with the single
jointly selected infinite collection at every positive companion index. -/
theorem all_seeds_independent : AlgebraicIndependent (RatFunc ℂ) withSeeds := by
  apply LucasRelations.seeds_independent.sumElim_of_tower
    (S := field seeds) _ all_companions_over_all_seed_derivatives
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.AllIndices
