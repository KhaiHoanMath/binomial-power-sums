import BinomialPowerSums.MinimalPeriodIsomorphism
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Passing from finite jet families to arbitrary rational representatives

A polynomial correction is invisible modulo the base field of rational
functions. For a finite family of labels, the chosen representatives generate
a subalgebra containing every original series. A transcendence degree
comparison transfers algebraic independence without any change of basis
matrix in the hypotheses. The last step allows infinitely many labels.
-/

namespace BinomialPowerSums.CompanionJets

open Set Filter
open scoped PowerSeries LaurentSeries RatFunc

noncomputable section

/-- If an independent finite tuple is polynomial in another tuple of
the same length, the second tuple is also independent. -/
theorem independent_of_mem_adjoin {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Finite ι] {x y : ι → L} (hx : AlgebraicIndependent K x)
    (hxy : ∀ i, x i ∈ Algebra.adjoin K (range y)) : AlgebraicIndependent K y := by
  let A := Algebra.adjoin K (range y)
  let x' : ι → A := fun i ↦ ⟨x i, hxy i⟩
  let y' : ι → A := fun i ↦ ⟨y i, Algebra.subset_adjoin (mem_range_self i)⟩
  have hx' : AlgebraicIndependent K x' := AlgebraicIndependent.of_comp A.val hx
  have hgen : Algebra.adjoin K (range y') = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val]
    rfl
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin K (range y')) A := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin K (range y') := by rw [hgen]; trivial
    exact isAlgebraic_algebraMap (A := A) (⟨a, ha⟩ : Algebra.adjoin K (range y'))
  have hy' := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K y'
    hx'.lift_cardinalMk_le_trdeg
  exact hy'.1.map' (f := A.val) Subtype.val_injective

/-- The formal expansion in the complex Laurent series field. -/
def series (u : ℕ → ℚ) : LaurentSeries ℂ :=
  (PowerSeries.mk fun n ↦ (u n : ℂ) : PowerSeries ℂ)

/-- Equality of rational germs changes the generating series by a polynomial. -/
theorem series_sub_of_eventuallyEq {u v : ℕ → ℚ} (h : u =ᶠ[atTop] v) :
    ∃ p : Polynomial ℂ, series u - series v = ((p : RatFunc ℂ) : LaurentSeries ℂ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let f := (PowerSeries.mk fun n ↦ (u n : ℂ)) - (PowerSeries.mk fun n ↦ (v n : ℂ))
  have hf : f = (PowerSeries.trunc N f : PowerSeries ℂ) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split
    · rfl
    · rename_i hn
      simp [f, hN n (Nat.le_of_not_gt hn)]
  refine ⟨PowerSeries.trunc N f, ?_⟩
  rw [← RatFunc.coe_coe, ← hf, PowerSeries.coe_sub]
  rfl

abbrev SequenceGerm := Germ (atTop : Filter ℕ) ℚ

/-- A change of basis of germs, with arbitrary (possibly different)
finite prefixes, gives a polynomial expression in the new series. -/
theorem series_mem_of_germ_mem_span {ι : Type*} [Fintype ι] {u : ℕ → ℚ}
    {v : ι → ℕ → ℚ} (h : (u : SequenceGerm) ∈
      Submodule.span ℚ (range fun i ↦ (v i : SequenceGerm)))
    (A : Subalgebra (RatFunc ℂ) (LaurentSeries ℂ)) (hv : ∀ i, series (v i) ∈ A) :
    series u ∈ A := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  let w : ℕ → ℚ := ∑ i, c i • v i
  have hw : u =ᶠ[atTop] w := by
    apply Germ.coe_eq.mp
    change (u : SequenceGerm) = Germ.coeRingHom atTop (R := ℚ) w
    unfold w
    rw [map_sum]
    exact hc.symm
  obtain ⟨p, hp⟩ := series_sub_of_eventuallyEq hw
  have hw' : series w = ∑ i, ((Polynomial.C (c i : ℂ) : RatFunc ℂ) : LaurentSeries ℂ) *
      series (v i) := by
    have he : (PowerSeries.mk fun n ↦ (w n : ℂ)) =
        ∑ i, PowerSeries.C (c i : ℂ) * (PowerSeries.mk fun n ↦ (v i n : ℂ)) := by
      ext n
      simp [w, Finset.sum_apply, PowerSeries.coeff_C_mul]
    unfold series
    rw [he]
    change (HahnSeries.ofPowerSeries ℤ ℂ) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← RatFunc.coe_coe, Polynomial.coe_C, map_mul]
  rw [sub_eq_iff_eq_add.mp hp, hw']
  exact A.add_mem (A.algebraMap_mem _) (A.sum_mem fun i _ ↦ A.mul_mem (A.algebraMap_mem _) (hv i))

section Families

variable {F : Type*} {m : F → ℕ}
  (C U : ∀ f, Fin (m f) → ℕ → ℚ)

/-- All members indexed by finitely many labels at once. -/
def tuple (t : Set F) (i : Σ f : t, Fin (m f.val)) : LaurentSeries ℂ :=
  series (C i.1 i.2)

/-- The passage to arbitrary families and representatives needs only
spanning in the direction from the chosen germs to the canonical ones.
In particular this applies to every basis of rational solution germs. -/
theorem representatives_of_finite_independence
    (hind : ∀ t : Set F, t.Finite → AlgebraicIndependent (RatFunc ℂ) (tuple C t))
    (hspan : ∀ f j, (C f j : SequenceGerm) ∈
      Submodule.span ℚ (range fun i ↦ (U f i : SequenceGerm))) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ f, Fin (m f) ↦ series (U i.1 i.2)) := by
  refine algebraicIndependent_of_finite_type fun s hs ↦ ?_
  let t : Set F := Sigma.fst '' s
  have ht : t.Finite := hs.image _
  let := ht.fintype
  have htU : AlgebraicIndependent (RatFunc ℂ) (tuple U t) := by
    apply independent_of_mem_adjoin (hind t ht)
    rintro ⟨f, j⟩
    exact series_mem_of_germ_mem_span (hspan f j) _ fun i ↦
      Algebra.subset_adjoin (mem_range_self (f := tuple U t) ⟨f, i⟩)
  let e (i : s) : Σ f : t, Fin (m f.val) := ⟨⟨i.val.1, ⟨i.val, i.property, rfl⟩⟩, i.val.2⟩
  refine htU.comp e ?_
  intro i j h
  apply Subtype.ext
  exact congrArg (fun z : Σ f : t, Fin (m f.val) ↦ (⟨z.1.val, z.2⟩ : Σ f, Fin (m f))) h

end Families

end
end BinomialPowerSums.CompanionJets

/-! # Consequences of finite jet independence for both binomial families

This file isolates the implication from the independence part of Theorem
12.1 to Theorem 1.5. The finite jet independence hypothesis is explicit.
The series, spaces of germs, derivative counts and base field are those of
the two binomial families.
-/

namespace BinomialPowerSums.CompanionJets

open Set Filter Companions AperySpace
open scoped PowerSeries LaurentSeries RatFunc

noncomputable section

/-- The parameter `s` in either constructor denotes exponent `s+3`. -/
inductive Label
  | ordinary (s : ℕ)
  | alternating (s : ℕ)

namespace Label

def exponent : Label → ℕ
  | ordinary s | alternating s => s+3

def width : Label → ℕ
  | ordinary s => (s+4)/2
  | alternating s => (s+3)/2

def order : Label → ℕ
  | ordinary s => (s+4)^2/8
  | alternating s => (s+3)^2/4

def homogeneous (f : Label) : ℕ := (f.exponent-2)/4+1

def correction (f : Label) : ℕ := if 2 ∣ f.exponent then 1 else 0

def depth (f : Label) (j : Fin f.width) : ℕ :=
  if j.val < f.homogeneous then f.order - j.val - f.correction else f.order

theorem homogeneous_lt_order (f : Label) : f.homogeneous < f.order := by
  cases f with
  | ordinary s =>
    change (s+3-2)/4+1 < (s+4)^2/8
    have h : 8*s+16 ≤ (s+4)^2 := by nlinarith
    omega
  | alternating s =>
    change (s+3-2)/4+1 < (s+3)^2/4
    have h : 6*s+9 ≤ (s+3)^2 := by nlinarith
    omega

theorem depth_pos (f : Label) (j : Fin f.width) : 0 < f.depth j := by
  have h := f.homogeneous_lt_order
  unfold depth correction
  split_ifs <;> omega

def companion : (f : Label) → Fin f.width → ℕ → ℚ
  | ordinary s, j => ordinaryCompanion (s+3) j.val
  | alternating s, j => alternatingCompanion (s+3) j.val

/-- These are precisely the ranges occurring in
`ordinary_minimal_solution_iff` and `alternating_minimal_solution_iff`. -/
def solutions : Label → Submodule ℚ SequenceGerm
  | ordinary s => (companionGerm (s+2) ((s+4)/2)).range
  | alternating s => (alternatingGerm (s+1) ((s+3)/2)).range

theorem companion_mem (f : Label) (j : Fin f.width) :
    (f.companion j : SequenceGerm) ∈ f.solutions := by
  cases f with
  | ordinary s =>
    change Fin ((s+4)/2) at j
    refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
    apply Germ.coe_eq.mpr
    filter_upwards with n
    change (∑ i : Fin ((s+4)/2), (if i = j then (1:ℚ) else 0) *
      ordinaryCompanion (s+3) i.val n) = ordinaryCompanion (s+3) j.val n
    simp
  | alternating s =>
    change Fin ((s+3)/2) at j
    refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
    apply Germ.coe_eq.mpr
    filter_upwards with n
    change (∑ i : Fin ((s+3)/2), (if i = j then (1:ℚ) else 0) *
      alternatingCompanion (s+3) i.val n) = alternatingCompanion (s+3) j.val n
    simp

def seedIndex (f : Label) : Fin f.width := ⟨0, by cases f <;> simp [width]⟩

theorem seed_depth (f : Label) : f.depth f.seedIndex = f.order - f.correction := by
  simp [depth, seedIndex, homogeneous]

end Label

def jet (u : ℕ → ℚ) (k : ℕ) : LaurentSeries ℂ :=
  (((PowerSeries.derivative ℂ)^[k]) (PowerSeries.mk fun n ↦ (u n : ℂ)) : PowerSeries ℂ)

/-- The finite tuples in the displayed transcendence basis in §12. -/
def selected (t : Set Label)
    (z : Σ f : t, Σ j : Fin f.val.width, Fin (f.val.depth j)) : LaurentSeries ℂ :=
  jet (z.1.val.companion z.2.1) z.2.2.val

/-- The precise independence input still needed from the monodromy argument. -/
def FiniteJetIndependence : Prop :=
  ∀ t : Set Label, t.Finite → AlgebraicIndependent (RatFunc ℂ) (selected t)

theorem companions_independent_of_jets (h : FiniteJetIndependence)
    (t : Set Label) (ht : t.Finite) :
    AlgebraicIndependent (RatFunc ℂ) (tuple Label.companion t) := by
  let e (i : Σ f : t, Fin f.val.width) : Σ f : t, Σ j : Fin f.val.width, Fin (f.val.depth j) :=
    ⟨i.1, i.2, ⟨0, i.1.val.depth_pos i.2⟩⟩
  refine (h t ht).comp e ?_
  intro i j he
  exact congrArg (fun z : Σ f : t, Σ j : Fin f.val.width, Fin (f.val.depth j) ↦
    (⟨z.1, z.2.1⟩ : Σ f : t, Fin f.val.width)) he

/-- Theorem 1.5 follows from the finite jet independence part of Theorem
12.1. Each family may be assigned an arbitrary rational basis, and the
representatives may differ from the canonical ones at arbitrary finite sets
of indices. -/
theorem all_bases_of_finite_jets (h : FiniteJetIndependence)
    (B : ∀ f : Label, Module.Basis (Fin f.width) ℚ f.solutions)
    (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hU : ∀ f i, (U f i : SequenceGerm) = (B f i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ f : Label, Fin f.width ↦ series (U i.1 i.2)) := by
  refine representatives_of_finite_independence Label.companion U
    (companions_independent_of_jets h) ?_
  intro f j
  let x : f.solutions := ⟨_, f.companion_mem j⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨(B f).repr x, ?_⟩
  have he := congrArg f.solutions.subtype ((B f).sum_repr x)
  rw [map_sum] at he
  simpa only [hU, map_smul, Submodule.subtype_apply] using he

end
end BinomialPowerSums.CompanionJets

/-! # The minimal recurrences and Theorem 1.5

The domains used for change of basis are exactly the rational spaces
of solutions of *any* annihilator at the proven least order.
-/

namespace BinomialPowerSums.CompanionJets

open Filter AperySpace FactorCriterion

open scoped LaurentSeries RatFunc PowerSeries
noncomputable section

def Label.source : Label → ℕ → ℂ
  | .ordinary s, n => BinomialPowerSums.ordinary (s+3) n
  | .alternating s, n => BinomialPowerSums.alternating (s+3) n

theorem Label.solution_space (f : Label) (Q : Fin (f.width+1) → RatFunc ℂ)
    (hl : Q (Fin.last _) ≠ 0) (hf : Ann Q f.source) :
    rationalSolutions Q = f.solutions := by
  cases f with
  | ordinary s =>
    ext g
    induction g using Germ.inductionOn with
    | _ u =>
      exact (mem_rationalSolutions Q u).trans
        (ordinary_minimal_solution_iff (s := s+2) Q hl (ordinary_least_order _ (by omega)) hf u)
  | alternating s =>
    ext g
    induction g using Germ.inductionOn with
    | _ u =>
      exact (mem_rationalSolutions Q u).trans
        (alternating_minimal_solution_iff (s+1) Q hl (alternating_least_order (by omega)) hf u)

/-- The full assertion for arbitrary representatives of bases of the
minimal recurrence spaces, conditional on finite jet independence. -/
theorem all_minimal_recurrences (h : FiniteJetIndependence)
    (Q : ∀ f : Label, Fin (f.width+1) → RatFunc ℂ)
    (hl : ∀ f, Q f (Fin.last _) ≠ 0) (hf : ∀ f, Ann (Q f) f.source)
    (B : ∀ f : Label, Module.Basis (Fin f.width) ℚ (rationalSolutions (Q f)))
    (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hU : ∀ f i, (U f i : SequenceGerm) = (B f i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ f : Label, Fin f.width ↦ series (U i.1 i.2)) := by
  have transfer (A : Label → Submodule ℚ SequenceGerm) (hA : A = Label.solutions)
      (C : ∀ f : Label, Module.Basis (Fin f.width) ℚ (A f))
      (hC : ∀ f i, (U f i : SequenceGerm) = (C f i).val) :
      AlgebraicIndependent (RatFunc ℂ)
        (fun i : Σ f : Label, Fin f.width ↦ series (U i.1 i.2)) := by
    subst A
    exact all_bases_of_finite_jets h C U hC
  exact transfer (fun f ↦ rationalSolutions (Q f))
    (funext fun f ↦ f.solution_space _ (hl f) (hf f)) B hU

end
end BinomialPowerSums.CompanionJets
