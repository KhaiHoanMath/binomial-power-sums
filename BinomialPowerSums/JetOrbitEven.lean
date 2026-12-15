import BinomialPowerSums.JetOrbitDepth
import BinomialPowerSums.SeedMixtureOrderFormula
import BinomialPowerSums.SeedMixtureLinearJets

/-!
# First-row degrees for the full homogeneous Taylor span

The original and signed Taylor equations give a linear dependence at
the full scalar order. At even exponents the invariant form gives a
dependence one step earlier. Under the corresponding classical image
theorem this identifies the first dependence of every nonzero Taylor
solution, including each low companion in either family.
-/

namespace BinomialPowerSums.CompanionJets

open SeedGalois SeedJordan FifthComplex Companions Set
  SeedScalarTaylorContinuation SeedFactorialContinuation SeedScalarProductRankContinuation
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 10000

local instance orbitEvenCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance orbitEvenDiffL : Differential L := ⟨laurentD⟩

private theorem canonical_nonzero (f : Label) (j : Fin f.width) :
    (fun n => (f.companion j n : ℂ)) ≠ 0 := by
  intro h
  apply companion_not_eventually_zero f j
  apply Filter.Eventually.of_forall
  intro n
  have he : (f.companion j n : ℂ) = 0 := congrFun h n
  exact_mod_cast he

private theorem single_column (r j : ℕ) (hr : 3 ≤ r) (hj : j < (r-2)/4+1)
    (u : ℕ → ℕ → ℚ) :
    ∃ c : Fin ((r+2)/4) → ℂ, ∀ n,
      (u j n : ℂ) = ∑ i, c i * (u i.val n : ℂ) := by
  let k : Fin ((r+2)/4) := ⟨j,by omega⟩
  refine ⟨Pi.single k 1,fun n => ?_⟩
  simp [Pi.single_apply,ite_mul,k]

private theorem correction_eq (f : Label) :
    f.correction = if Even f.exponent then 1 else 0 := by
  simp only [Label.correction,even_iff_two_dvd]

private theorem full_length (f : Label) :
    blockLength f.order f.exponent 0 = f.order - f.correction := by
  rw [blockLength,Nat.sub_zero,correction_eq]

/-- Membership of a Taylor coefficient sequence in the complex span of
the homogeneous canonical rows. -/
def Label.taylorRow : Label → (ℕ → ℂ) → Prop
  | .ordinary s, u => ∃ c : Fin ((s+3+2)/4) → ℂ, ∀ n,
      u n = ∑ i, c i * (ordinaryCompanion (s+3) i.val n : ℂ)
  | .alternating s, u => ∃ c : Fin ((s+3+2)/4) → ℂ, ∀ n,
      u n = ∑ i, c i * (alternatingCompanion (s+3) i.val n : ℂ)

theorem Label.companion_taylorRow (f : Label) (j : Fin f.width) (hj : j.val < f.homogeneous) :
    f.taylorRow (fun n => (f.companion j n : ℂ)) := by
  cases f with
  | ordinary s => exact single_column (s+3) j.val (by omega) hj (ordinaryCompanion (s+3))
  | alternating s => exact single_column (s+3) j.val (by omega) hj (alternatingCompanion (s+3))

section Ordinary
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance orbitEvenDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

def ordinaryClassical (s : ℕ) : Prop :=
  ClassicalImage (s+3) (ordinaryFrame (s+3) (by omega))

end Ordinary

section Alternating
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

def alternatingClassical (s : ℕ) : Prop :=
  ClassicalImage (s+3) (alternatingFrame (s+3) (by omega))

end Alternating

/-- The classical image of the actual restored frame of this label. -/
def Label.classicalImage : Label → Prop
  | .ordinary s => ordinaryClassical s
  | .alternating s => alternatingClassical s

private theorem recast (m n : ℕ) (he : m = n) (v : ℕ → ℕ → ℚ) (u : ℕ → ℂ)
    (h : ∃ c : Fin m → ℂ, ∀ k, u k = ∑ i, c i * (v i.val k : ℂ)) :
    ∃ c : Fin n → ℂ, ∀ k, u k = ∑ i, c i * (v i.val k : ℂ) := by
  subst n
  exact h

private theorem expansion (f : Label) (u : ℕ → ℂ) (hc : f.taylorRow u) :
    ∃ c, SeedMixture.lowSeries f c = ComplexSeed.jet u 0 := by
  cases f with
  | ordinary s =>
    let n := (Label.ordinary s).homogeneous
    have hn : (s+3+2)/4 = n := by
      simp only [n,Label.homogeneous,Label.exponent]
      omega
    obtain ⟨c,hc'⟩ := recast _ _ hn (ordinaryCompanion (s+3)) u hc
    exact ⟨c,(SeedMixture.taylor_combination (fun i : Fin n =>
      ordinaryCompanion (s+3) i.val) c hc').symm⟩
  | alternating s =>
    let n := (Label.alternating s).homogeneous
    have hn : (s+3+2)/4 = n := by
      simp only [n,Label.homogeneous,Label.exponent]
      omega
    obtain ⟨c,hc'⟩ := recast _ _ hn (alternatingCompanion (s+3)) u hc
    exact ⟨c,(SeedMixture.taylor_combination (fun i : Fin n =>
      alternatingCompanion (s+3) i.val) c hc').symm⟩

private theorem taylor_evaluation (f : Label) (u : ℕ → ℂ) (hc : f.taylorRow u) :
    ∃ φ : SeedMixture.block f →ₗ[K] L, ∀ i, φ (SeedMixture.vector f i) = ComplexSeed.jet u i := by
  obtain ⟨φ,hφ,h0⟩ := (SeedMixture.lowSeries_iff f _).mpr (expansion f u hc)
  refine ⟨φ,?_⟩
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [← ComplexSeed.deriv_jet,← ih,← SeedMixture.step]
    exact hφ _

private theorem order_relation (f : Label) (u : ℕ → ℂ) (hc : f.taylorRow u) :
    ¬ AlgebraicIndependent K (fun i : Fin (f.order+1) => ComplexSeed.jet u i.val) := by
  intro hi
  obtain ⟨φ,hφ⟩ := taylor_evaluation f u hc
  obtain ⟨A,hA,h,_⟩ := SeedMixture.equation f
  have he := congrArg φ h
  simp only [map_sum,map_smul,map_zero,hφ] at he
  exact one_ne_zero (hA.symm.trans (Fintype.linearIndependent_iff.mp hi.linearIndependent A he _))

theorem taylor_initial (f : Label) (u : ℕ → ℂ) (hu : u ≠ 0) (hc : f.taylorRow u)
    (hg : f.classicalImage) :
    AlgebraicIndependent K (fun k : Fin (f.order - f.correction) => ComplexSeed.jet u k.val) := by
  rw [← full_length f]
  cases f with
  | ordinary s => exact ordinary_taylor_initial (s+3) (by omega) u hu hc hg
  | alternating s => exact alternating_taylor_initial (s+3) (by omega) u hu hc hg

/-- The relation at the corrected order holds without a full-image
assumption in both families. -/
theorem taylor_dependence (f : Label) (u : ℕ → ℂ) (hu : u ≠ 0) (hc : f.taylorRow u) :
    ¬ AlgebraicIndependent K (fun k : Fin (f.order - f.correction + 1) =>
      ComplexSeed.jet u k.val) := by
  rw [correction_eq]
  by_cases hev : Even f.exponent
  · rw [if_pos hev]
    have hn : 1 ≤ f.order := Nat.le_trans (Nat.succ_pos _) f.homogeneous_lt_order
    rw [Nat.sub_add_cancel hn]
    cases f with
    | ordinary s => exact ordinary_taylor_dependence (s+3) (by omega) u hu hc hev
    | alternating s => exact alternating_taylor_dependence (s+3) (by omega) u hu hc hev
  · rw [if_neg hev,Nat.sub_zero]
    exact order_relation f u hc

/-- The initial independent string for any single nonzero homogeneous
column has the same length as for the seed. -/
theorem homogeneous_initial (f : Label) (j : Fin f.width) (hj : j.val < f.homogeneous)
    (hg : f.classicalImage) :
    AlgebraicIndependent K (fun k : Fin (f.order - f.correction) =>
      jet (f.companion j) k.val) :=
  taylor_initial f _ (canonical_nonzero f j) (f.companion_taylorRow j hj) hg

section
variable {t : Set Label} (ord : CompanionIndex t → ℕ) (i : CompanionIndex t)
  (hj : i.2.val < i.1.val.homogeneous)

include hj

/-- With the full classical image, any homogeneous row in the first
position contributes its order minus the parity correction. -/
theorem homogeneous_relativeDepth_of_first (hg : i.1.val.classicalImage)
    (hfirst : ∀ j, ord i ≤ ord j) :
    relativeDepth ord i = i.1.val.order - i.1.val.correction :=
  le_antisymm (homogeneous_relativeDepth_le ord i hj)
    (le_relativeDepth_of_first ord i hfirst (homogeneous_initial _ _ hj hg))

theorem homogeneous_even_relativeDepth_of_first (hev : Even i.1.val.exponent)
    (hg : i.1.val.classicalImage) (hfirst : ∀ j, ord i ≤ ord j) :
    relativeDepth ord i = i.1.val.order - 1 := by
  rw [homogeneous_relativeDepth_of_first ord i hj hg hfirst,correction_eq,if_pos hev]

theorem homogeneous_odd_relativeDepth_of_first (ho : Odd i.1.val.exponent)
    (hg : i.1.val.classicalImage) (hfirst : ∀ j, ord i ≤ ord j) :
    relativeDepth ord i = i.1.val.order := by
  rw [homogeneous_relativeDepth_of_first ord i hj hg hfirst,correction_eq,
    if_neg (Nat.not_even_iff_odd.mpr ho),Nat.sub_zero]

end



local instance (priority := 2300) orbitEvenFieldBase (S : IntermediateField K L) : Algebra K S :=
  S.toSubalgebra.algebra

/-- An arbitrary nonzero Taylor solution at an arbitrary exponent has
the same unconditional upper bound as any canonical homogeneous row. -/
theorem taylor_trdeg_le (f : Label) (u : ℕ → ℂ) (hu : u ≠ 0) (hc : f.taylorRow u) :
    Algebra.trdeg K (IntermediateField.adjoin K (range (ComplexSeed.jet u))) ≤
      ↑(f.order - f.correction) :=
  jet_trdeg_le_of_dependent laurentD stable_ratfunc (y := ComplexSeed.jet u)
    (fun i => ComplexSeed.deriv_jet u i) (taylor_dependence f u hu hc)

/-- The first corrected string is a transcendence basis of the entire
derivative field of any nonzero complex Taylor combination once the
classical image has been established. -/
theorem classical_taylor_basis (f : Label) (u : ℕ → ℂ) (hu : u ≠ 0) (hc : f.taylorRow u)
    (hg : f.classicalImage) :
    let y := ComplexSeed.jet u
    let S := IntermediateField.adjoin K (range y)
    Algebra.trdeg K S = ↑(f.order - f.correction) ∧ IsTranscendenceBasis K
      (fun i : Fin (f.order - f.correction) =>
        (⟨y i.val,IntermediateField.subset_adjoin _ _ (mem_range_self _)⟩ : S)) :=
  jet_basis_of_first_dependence laurentD stable_ratfunc (y := ComplexSeed.jet u)
    (fun i => ComplexSeed.deriv_jet u i) (taylor_initial f u hu hc hg)
    (taylor_dependence f u hu hc)

open LucasRelations

theorem classical_seed_basis (f : Label) (hg : f.classicalImage) :
    Algebra.trdeg K (seedDifferentialField {f}) = ↑(f.order - f.correction) ∧
      IsTranscendenceBasis K (seedInitial f (f.order - f.correction)) := by
  have h : f.seedIndex.val < f.homogeneous := by simp [Label.seedIndex,Label.homogeneous]
  exact seed_basis_of_first_dependence f (homogeneous_initial f _ h hg)
    (taylor_dependence f _ (canonical_nonzero f _) (f.companion_taylorRow _ h))

/-- Removing the independent seed scaling subtracts one further degree. -/
theorem classical_projective_degree (f : Label) (hg : f.classicalImage) :
    Algebra.trdeg K (projectiveSeedField {f}) = ↑(f.order - f.correction - 1) := by
  have ht := (classical_seed_basis f hg).1
  have hn : 1 ≤ f.order - f.correction := by
    rw [← f.seed_depth]
    exact f.depth_pos _
  rw [seedDifferentialField_trdeg,Cardinal.mk_singleton] at ht
  apply Cardinal.add_one_inj.mp
  rw [ht,← Nat.cast_succ,
    show (f.order - f.correction - 1).succ = f.order - f.correction by omega]


end
end BinomialPowerSums.CompanionJets
