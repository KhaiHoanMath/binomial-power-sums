import BinomialPowerSums.CoincidentSignedRecovery
import BinomialPowerSums.CoincidentOddRank
import BinomialPowerSums.LucasFamilySeeds
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Cofinite

/-! # Unbounded selected alternating multiplicity at every positive index

The actual odd harmonic asymptotics select an infinite independent
family. Signed digit contraction and weighted half-prime flows recover
actual alternating companions, all inside their recurrence ranges.
The exponent sequence is selected, rather than arbitrarily prescribed.
Each theorem concerns one fixed repeated positive index.
-/
namespace BinomialPowerSums.Coincident.AlternatingEveryIndex
open PowerSeries Filter Companions CompanionJets PrimeJet SignedHarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem exists_selection :
    ∃ e : ℕ → ℕ, StrictMono e ∧ (∀ i,4 ≤ e i) ∧
      LinearIndependent ℚ (fun i ↦ halfAffine (e i)) := by
  obtain ⟨e,he,hr,hlin⟩ := OddHarmonicRank.exists_independent_affine
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop he.nat_tendsto_atTop
  exact ⟨e ∘ φ,hm,fun i ↦ hr (φ i),hlin.comp φ hφ.injective⟩

private def parameters : ℕ → ℕ := exists_selection.choose

private theorem parameters_strictMono : StrictMono parameters := exists_selection.choose_spec.1

private theorem parameters_ge_four (i : ℕ) : 4 ≤ parameters i :=
  exists_selection.choose_spec.2.1 i

private theorem parameters_independent :
    LinearIndependent ℚ (fun i ↦ halfAffine (parameters i)) :=
  exists_selection.choose_spec.2.2

private theorem parameters_bound (i : ℕ) : i+4 ≤ parameters i := by
  induction i with
  | zero => simpa using parameters_ge_four 0
  | succ i ih =>
    have h := parameters_strictMono (Nat.lt_succ_self i)
    simp only [Nat.succ_eq_add_one] at h ⊢
    omega

/-- A strictly increasing tail of actual exponents, far enough into the
canonical alternating recurrence range for the requested index. -/
def exponents (j i : ℕ) : ℕ := parameters (i+2*j)+1

theorem exponents_strictMono (j : ℕ) : StrictMono (exponents j) := by
  intro a b hab
  exact Nat.add_lt_add_right (parameters_strictMono (Nat.add_lt_add_right hab _)) _

theorem exponents_bound (j i : ℕ) : i+2*j+5 ≤ exponents j i := by
  have h := parameters_bound (i+2*j)
  unfold exponents
  omega

theorem in_recurrence_range (j i : ℕ) : j < exponents j i/2 := by
  have h := exponents_bound j i
  omega

def alternatingRows (j i : ℕ) : LaurentSeries ℂ :=
  series (alternatingCompanion (exponents j i) j)

/-- For every positive companion index, an infinite selected sequence of
actual alternating companions is independent over every seed derivative
in both families. -/
theorem alternating_over_all_seed_derivatives (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (field seeds) (alternatingRows j) := by
  have hlin := parameters_independent.comp (fun i ↦ i+2*j)
    (fun _ _ h ↦ Nat.add_right_cancel h)
  have h := companions_of_linearIndependent j hj (fun i ↦ parameters (i+2*j))
    (fun i ↦ (by decide : 2 ≤ 4).trans (parameters_ge_four _))
    (fun i ↦ in_recurrence_range j i) hlin
  convert h using 1
  funext i
  exact (lift_mk _).symm

/-- There is no finite bound on coincident alternating multiplicity at
any requested positive index. Every selected exponent is in range. -/
theorem arbitrarily_many_at_every_positive_index (j N : ℕ) (hj : 0 < j) :
    ∃ e : Fin N → ℕ, Function.Injective e ∧ (∀ i,3 ≤ e i ∧ j < e i/2) ∧
      AlgebraicIndependent (field seeds)
        (fun i ↦ series (alternatingCompanion (e i) j)) := by
  refine ⟨fun i ↦ exponents j i.val,(exponents_strictMono j).injective.comp Fin.val_injective,
    fun i ↦ ⟨by
      change 3 ≤ exponents j i.val
      have := exponents_bound j i.val
      omega,in_recurrence_range j i.val⟩,?_⟩
  exact (alternating_over_all_seed_derivatives j hj).comp
    (fun i : Fin N ↦ i.val) Fin.val_injective

def initial (j : ℕ) : ℕ ⊕ Label → LaurentSeries ℂ :=
  Sum.elim (alternatingRows j) (fun f ↦ series (f.companion f.seedIndex))

/-- All seed values coexist with the infinitely repeated alternating
index over the original rational-function field. -/
theorem all_seeds_independent (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (RatFunc ℂ) (initial j) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _
    (alternating_over_all_seed_derivatives j hj)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.AlternatingEveryIndex
