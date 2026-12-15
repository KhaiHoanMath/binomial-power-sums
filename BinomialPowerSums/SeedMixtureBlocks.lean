import BinomialPowerSums.ComplexSeedSimple
import BinomialPowerSums.HigherJetGeneration
import BinomialPowerSums.FifthDerivativeSeparation

/-!
# Derivative blocks modulo a differential subspace

The initial derivatives of the seed give a basis over ℂ(z). For any
rational representative of a solution germ the same equation holds up
to a rational function. Thus evaluation of that basis on the new row
is horizontal in any quotient of ℂ((z)) killing ℂ(z). This includes
representatives of the zero germ and arbitrary finite initial changes.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets LucasRelations Companions Filter
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- The concrete derivative span of a seed. -/
abbrev block (f : Label) := ComplexSeed.spanJets f.source f.order

theorem least (f : Label) : ComplexSeed.Least f.source f.order := by
  cases f with
  | ordinary s => exact ComplexSeed.ordinary_least (s+3) (by omega)
  | alternating s => exact ComplexSeed.alternating_least (s+3) (by omega)

def connection (f : Label) : Connection K (block f) := ComplexSeed.moduleOf (least f)

theorem simple (f : Label) : (connection f).Simple := by
  cases f with
  | ordinary s => exact ComplexSeed.ordinary_simple (s+3) (by omega)
  | alternating s => exact ComplexSeed.alternating_simple (s+3) (by omega)

theorem rank (f : Label) : Module.finrank K (block f) = f.order :=
  ComplexSeed.finrank_spanJets (least f)

theorem source_eq (f : Label) :
    f.source = fun n => ((f.companion f.seedIndex n : ℚ) : ℂ) := by
  funext n
  cases f with
  | ordinary s =>
    change (ordinary (s+3) n : ℂ) = (ordinaryCompanion (s+3) 0 n : ℂ)
    simp [ordinaryCompanion_zero]
  | alternating s =>
    change (alternating (s+3) n : ℂ) = (alternatingCompanion (s+3) 0 n : ℂ)
    simp [alternatingCompanion_zero]

theorem jet_eq (f : Label) (n : ℕ) :
    ComplexSeed.jet f.source n = jet (f.companion f.seedIndex) n := by
  rw [source_eq]
  rfl

def vector (f : Label) (n : ℕ) : block f :=
  ⟨_,ComplexSeed.all_mem (least f) n⟩

theorem step (f : Label) (n : ℕ) :
    (connection f).deriv (vector f n) = vector f (n+1) :=
  Subtype.ext (ComplexSeed.deriv_jet _ _)

theorem vector_ne_zero (f : Label) : vector f 0 ≠ 0 := by
  intro h
  apply seed_series_ne_zero f
  change jet (f.companion f.seedIndex) 0 = 0
  rw [← jet_eq]
  exact congrArg Subtype.val h

def basis (f : Label) : Module.Basis (Fin f.order) K (block f) :=
  Module.Basis.span (ComplexSeed.independent (least f))

theorem basis_eq (f : Label) (i : Fin f.order) : basis f i = vector f i.val :=
  Module.Basis.span_apply _ _

/-- A common monic row of exact order. -/
theorem equation (f : Label) :
    ∃ A : Fin (f.order+1) → K, A (Fin.last f.order) = 1 ∧
      (∑ i, A i • vector f i.val) = 0 ∧
      ∀ u : ℕ → ℚ, (u : SequenceGerm) ∈ f.solutions → (u : SequenceGerm) ≠ 0 →
        ∃ b : K, (∑ i, A i • jet u i.val) = (b : L) := by
  obtain ⟨m,hm,A,hA,he⟩ := common_jet_equation f
  obtain ⟨b,hb⟩ := he _ (f.companion_mem f.seedIndex)
    (companion_not_eventually_zero f _)
  have h0 : (∑ i, A i • ComplexSeed.jet f.source i.val) = 0 := by
    simp_rw [jet_eq,Algebra.smul_def]
    rw [hb,seed_forcing_eq_zero f A b hb,map_zero]
  have heq : m = f.order := hm.antisymm ((least f).2
    ⟨A,⟨_,hA.trans_ne one_ne_zero⟩,h0⟩)
  subst m
  refine ⟨A,hA,?_,fun u hu hn => he u hu (fun h => hn (Germ.coe_eq.mpr h))⟩
  apply (block f).injective_subtype
  rw [map_sum,map_zero]
  simp only [map_smul,Submodule.subtype_apply,vector]
  exact h0

variable (S : Submodule K L) (hS : ComplexSeed.ambient.Stable S)

/-- Evaluation on a representative, modulo the subspace S. -/
def evaluate (f : Label) (u : ℕ → ℚ) : block f →ₗ[K] (L ⧸ S) :=
  (basis f).constr K (fun i => S.mkQ (jet u i.val))

theorem evaluate_initial (f : Label) (u : ℕ → ℚ) {i : ℕ} (hi : i < f.order) :
    evaluate S f u (vector f i) = S.mkQ (jet u i) := by
  rw [← basis_eq f ⟨i,hi⟩, evaluate, Module.Basis.constr_basis]

theorem evaluate_last (h1 : (1 : L) ∈ S) (f : Label) (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ f.solutions) :
    evaluate S f u (vector f f.order) = S.mkQ (jet u f.order) := by
  have hbase (b : K) : (b : L) ∈ S := by
    simpa only [Algebra.smul_def,mul_one] using S.smul_mem b h1
  obtain ⟨A,hA,hv,he⟩ := equation f
  have hw : S.mkQ (∑ i, A i • jet u i.val) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    by_cases hz : (u : SequenceGerm) = 0
    · apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      obtain ⟨b,hb⟩ := (IntermediateField.mem_bot.mp
        (FifthDerivativeSeparation.zero_jets u hz ⊥ i.val))
      exact hb ▸ hbase b
    obtain ⟨b,hb⟩ := he u hu hz
    rw [hb]
    exact hbase b
  have hv' := congrArg (evaluate S f u) hv
  rw [map_sum,Fin.sum_univ_castSucc,map_zero] at hv'
  rw [map_sum,Fin.sum_univ_castSucc] at hw
  simp only [map_smul,hA,one_smul,Fin.val_castSucc,Fin.val_last] at hv' hw
  simp_rw [show ∀ i : Fin f.order, evaluate S f u (vector f i.val) =
    S.mkQ (jet u i.val) from fun i => evaluate_initial S f u i.isLt] at hv'
  exact add_left_cancel (hv'.trans hw.symm)

include hS

theorem evaluate_horizontal (h1 : (1 : L) ∈ S) (f : Label) (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ f.solutions) :
    (connection f).Horizontal (ComplexSeed.ambient.quotient S hS) (evaluate S f u) := by
  let D := ComplexSeed.ambient.quotient S hS
  have hb (i : Fin f.order) : evaluate S f u ((connection f).deriv (basis f i)) =
      D.deriv (evaluate S f u (basis f i)) := by
    rw [basis_eq,step,evaluate_initial S f u i.isLt]
    change _ = S.mkQ (laurentD (jet u i.val))
    rw [laurentD_jet]
    rcases (show i.val + 1 ≤ f.order from i.isLt).lt_or_eq with h|h
    · exact evaluate_initial S f u h
    · rw [h]
      exact evaluate_last S h1 f u hu
  intro v
  rw [← (basis f).sum_repr v]
  simp only [map_sum,Connection.leibniz,map_add,map_smul,hb,D]

theorem evaluate_all (h1 : (1 : L) ∈ S) (f : Label) (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ f.solutions) (n : ℕ) :
    evaluate S f u (vector f n) = S.mkQ (jet u n) := by
  induction n with
  | zero => exact evaluate_initial S f u (Nat.zero_lt_of_lt f.homogeneous_lt_order)
  | succ n ih =>
    rw [← step,evaluate_horizontal S hS h1 f u hu,ih,← laurentD_jet]
    rfl

end
end BinomialPowerSums.SeedMixture
