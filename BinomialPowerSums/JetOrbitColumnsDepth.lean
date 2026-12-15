import BinomialPowerSums.JetOrbitColumnsTaylor
import BinomialPowerSums.JetOrbitEven

/-!
# Sharp homogeneous increments in the canonical ordering of one label

At a homogeneous companion index j, the actual relative transcendence
degree over the preceding full derivative fields is at most the
prescribed jet length. The classical image hypothesis for this one label
implies equality. No hypothesis on the inhomogeneous rows is needed.
-/

namespace BinomialPowerSums.CompanionJets

open SeedGalois
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- The ordered set of homogeneous columns in the Taylor description. -/
abbrev TaylorIndex (f : Label) := Fin ((f.exponent+2)/4)

theorem taylor_count (f : Label) : (f.exponent+2)/4 = f.homogeneous := by
  cases f <;> simp only [Label.homogeneous,Label.exponent] <;> omega

def taylorIndex (f : Label) (j : TaylorIndex f) : Fin f.width :=
  ⟨j.val,by
    have hj := j.isLt
    cases f <;> simp only [Label.width,Label.exponent] at * <;> omega⟩

def taylorSequence (f : Label) (j : TaylorIndex f) : ℕ → ℚ :=
  f.companion (taylorIndex f j)

theorem label_column_bounds (f : Label) :
    columnBounds (taylorSequence f) f.order f.exponent f.classicalImage := by
  cases f with
  | ordinary s => exact ordinary_column_bounds (s+3) (by omega)
  | alternating s => exact alternating_column_bounds (s+3) (by omega)

def taylorSlot (f : Label) (j : TaylorIndex f) : CompanionIndex {f} :=
  ⟨⟨f,rfl⟩,taylorIndex f j⟩

theorem taylor_length (f : Label) (j : TaylorIndex f) :
    jetLength (taylorSlot f j) = blockLength f.order f.exponent j.val := by
  have hj : j.val < f.homogeneous := (taylor_count f) ▸ j.isLt
  change f.depth (taylorIndex f j) = _
  simp only [Label.depth,Label.correction,taylorIndex,hj,if_true,blockLength,even_iff_two_dvd]

theorem taylor_previous (f : Label) (j : TaylorIndex f) :
    previous K derivatives singletonOrder (taylorSlot f j) =
      previous K (fun i => jet (taylorSequence f i)) Fin.val j := by
  unfold previous
  congr 1
  ext z
  constructor
  · rintro ⟨⟨⟨g,hg⟩,l⟩,hl,k,rfl⟩
    have he : g = f := hg
    subst g
    change l.val < j.val at hl
    exact ⟨⟨l.val,hl.trans j.isLt⟩,hl,k,rfl⟩
  · rintro ⟨l,hl,k,rfl⟩
    exact ⟨taylorSlot f l,hl,k,rfl⟩

theorem taylor_le_depth_iff (f : Label) (j : TaylorIndex f) (d : ℕ) :
    d ≤ relativeDepth singletonOrder (taylorSlot f j) ↔
      columnIndependent (taylorSequence f) j d := by
  rw [le_relativeDepth_iff,taylor_previous]
  rfl

/-- The invariant form enforces the full index and parity correction
even without the classical image equality. -/
theorem homogeneous_singleton_upper (f : Label) (i : CompanionIndex {f})
    (hi : i.2.val < f.homogeneous) :
    relativeDepth singletonOrder i ≤ jetLength i := by
  obtain ⟨⟨g,hg⟩,l⟩ := i
  have he : g = f := hg
  subst g
  change l.val < f.homogeneous at hi
  let j : TaylorIndex f := ⟨l.val,by rw [taylor_count]; exact hi⟩
  change relativeDepth singletonOrder (taylorSlot f j) ≤ jetLength (taylorSlot f j)
  rw [taylor_length]
  exact (label_column_bounds f j).1 _ ((taylor_le_depth_iff f j _).mp le_rfl)

/-- Equality at every homogeneous position for natural order and a
single classical image hypothesis. -/
theorem homogeneous_singleton_exact (f : Label) (i : CompanionIndex {f})
    (hi : i.2.val < f.homogeneous) (hg : f.classicalImage) :
    relativeDepth singletonOrder i = jetLength i := by
  refine le_antisymm (homogeneous_singleton_upper f i hi) ?_
  obtain ⟨⟨g,h⟩,l⟩ := i
  have he : g = f := h
  subst g
  change l.val < f.homogeneous at hi
  let j : TaylorIndex f := ⟨l.val,by rw [taylor_count]; exact hi⟩
  change jetLength (taylorSlot f j) ≤ relativeDepth singletonOrder (taylorSlot f j)
  rw [taylor_le_depth_iff,taylor_length]
  exact (label_column_bounds f j).2 hg

/-- All prescribed Taylor jets of the homogeneous rows simultaneously. -/
theorem homogeneous_jets_independent (f : Label) (hg : f.classicalImage) :
    AlgebraicIndependent K (fun z : Σ j : TaylorIndex f, Fin (jetLength (taylorSlot f j)) =>
      derivatives (taylorSlot f z.1) z.2.val) := by
  let d (j : TaylorIndex f) := jetLength (taylorSlot f j)
  let y := fun j => jet (taylorSequence f j)
  apply independent_blocks (s:=d) (fun i k => y i k.val)
    (previous K y Fin.val) Fin.val Fin.val_injective
  · intro i j hj k
    exact IntermediateField.subset_adjoin _ _ ⟨j,hj,k.val,rfl⟩
  · intro i
    change columnIndependent (taylorSequence f) i (jetLength (taylorSlot f i))
    rw [taylor_length]
    exact (label_column_bounds f i).2 hg

end
end BinomialPowerSums.CompanionJets
