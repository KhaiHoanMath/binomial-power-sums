import BinomialPowerSums.JetOrbitColumnsTail

/-!
# Shifted transcendence bases of an ordered Taylor family

Fix one label and an independent family of complex Taylor solutions.
A separate derivative shift is allowed in every row. The shifted
tails generate precisely the original derivative fields at each step,
so the sharp upper bounds and conditional equalities are unchanged.
-/

namespace BinomialPowerSums.CompanionJets.TaylorColumns

open SeedGalois Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local instance columnFieldCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance (priority := 2300) columnFieldBase (S : IntermediateField K L) : Algebra K S :=
  S.toSubalgebra.algebra
local instance (priority := 2301) columnFieldModule (S : IntermediateField K L) : Module K S :=
  @Algebra.toModule K S _ _ (columnFieldBase S)
local instance (priority := 2300) columnFieldTower (S : IntermediateField K L) :
    IsScalarTower K S L := IntermediateField.isScalarTower_mid' S

variable {m : ℕ} (f : Label) (p : Fin m → ℕ → ℂ)

def original (i : Fin m) := ComplexSeed.jet (p i)

def shifted (s : Fin m → ℕ) (i : Fin m) (k : ℕ) := ComplexSeed.jet (p i) (s i + k)

def lengths (i : Fin m) := blockLength f.order f.exponent i.val

def generated := IntermediateField.adjoin K (rows (original p) univ)

theorem original_step (i : Fin m) (k : ℕ) : laurentD (original p i k) = original p i (k+1) :=
  ComplexSeed.deriv_jet (p i) k

theorem shifted_step (s : Fin m → ℕ) (i : Fin m) (k : ℕ) :
    laurentD (shifted p s i k) = shifted p s i (k+1) :=
  ComplexSeed.deriv_jet (p i) (s i + k)

variable (hp : LinearIndependent ℂ p) (hc : ∀ i, f.taylorRow (p i))

include hc in
theorem shifted_previous (s : Fin m → ℕ) (i : Fin m) :
    previous K (shifted p s) Fin.val i = previous K (original p) Fin.val i := by
  unfold previous
  apply le_antisymm
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨j,hj,k,rfl⟩
    exact ⟨j,hj,s j+k,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,hj,k,rfl⟩
    have hle : IntermediateField.adjoin K (range (shifted p s j)) ≤
        previous K (shifted p s) Fin.val i := by
      apply IntermediateField.adjoin.mono
      rintro _ ⟨a,rfl⟩
      exact ⟨j,hj,a,rfl⟩
    unfold shifted at hle
    rw [tail_field f (p j) (hc j)] at hle
    exact hle (IntermediateField.subset_adjoin _ _ (mem_range_self k))

include hc in
theorem shifted_adjoin (s : Fin m → ℕ) (i : Fin m) (E : IntermediateField K L) :
    IntermediateField.adjoin E (range (shifted p s i)) =
      IntermediateField.adjoin E (range (original p i)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨j,rfl⟩
    exact ⟨s i+j,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    let T := IntermediateField.adjoin E (range (shifted p s i))
    have hle : IntermediateField.adjoin K (range (shifted p s i)) ≤ T.restrictScalars K := by
      apply IntermediateField.adjoin_le_iff.mpr
      exact IntermediateField.subset_adjoin E _
    unfold shifted at hle
    rw [tail_field f (p i) (hc i)] at hle
    exact hle (IntermediateField.subset_adjoin _ _ (mem_range_self a))

include hp hc

theorem relative_upper (i : Fin m) :
    Algebra.trdeg (previous K (original p) Fin.val i)
      (IntermediateField.adjoin (previous K (original p) Fin.val i) (range (original p i))) ≤
      ↑(lengths f i) := by
  apply jet_trdeg_le_of_dependent laurentD
    (stable_previous laurentD stable_ratfunc (original_step p) Fin.val i) (original_step p i)
  intro hi
  exact (Nat.lt_irrefl _) ((taylor_mixture_bounds f p hp hc i).1 _ hi)

theorem increments (hg : f.classicalImage) :
    Increments K (original p) Fin.val (lengths f) := by
  intro i
  apply le_antisymm (relative_upper f p hp hc i)
  exact (le_jet_trdeg_iff laurentD
    (stable_previous laurentD stable_ratfunc (original_step p) Fin.val i) (original_step p i)
    _).mpr ((taylor_mixture_bounds f p hp hc i).2 hg)

theorem shifted_increments (hg : f.classicalImage) (s : Fin m → ℕ) :
    Increments K (shifted p s) Fin.val (lengths f) := by
  intro i
  rw [shifted_previous f p hc s i,shifted_adjoin f p hc s i]
  exact increments f p hp hc hg i

theorem trdeg (hg : f.classicalImage) :
    Algebra.trdeg K (generated p) = ↑(∑ i : Fin m, lengths f i) :=
  (increments f p hp hc hg).total Fin.val_injective

theorem independent (hg : f.classicalImage) (s : Fin m → ℕ) :
    AlgebraicIndependent K (fun z : Σ i : Fin m, Fin (lengths f i) =>
      shifted p s z.1 z.2.val) := by
  have h := shifted_increments f p hp hc hg s
  exact h.independent laurentD Fin.val_injective stable_ratfunc (shifted_step p s)

omit hp hc in
def tuple (s : Fin m → ℕ) (z : Σ i : Fin m, Fin (lengths f i)) : generated p :=
  ⟨shifted p s z.1 z.2.val,IntermediateField.subset_adjoin _ _
    ⟨z.1,mem_univ _,s z.1+z.2.val,rfl⟩⟩

theorem basis (hg : f.classicalImage) (s : Fin m → ℕ) :
    IsTranscendenceBasis K (tuple f p s) := by
  have h : AlgebraicIndependent K (tuple f p s) :=
    AlgebraicIndependent.of_comp (generated p).val (independent f p hp hc hg s)
  apply h.isTranscendenceBasis_of_trdeg_le_of_finite
  rw [trdeg f p hp hc hg]
  simp [Fintype.card_sigma]

end
end BinomialPowerSums.CompanionJets.TaylorColumns
