import BinomialPowerSums.JetOrbitRelative
import BinomialPowerSums.JetOrbitDescent
import BinomialPowerSums.SeedGaloisHomogeneous

/-! # Initial derivative strings of homogeneous solutions of the two seed equations -/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Abstract
variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

open ComplexSeed SeedScalarProductRankContinuation SeedFactorialContinuation

omit [IsScalarTower ℂ K E] in
theorem value_first {V : Type} [AddCommGroup V] [Module ℂ V]
    {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Module.Basis (Fin n) ℂ V} {y : V →ₗ[ℂ] E}
    {hi : Function.Injective y}
    {hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ E c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K E (R i) * Differential.deriv^[i.val] (y w)) = 0}
    (w : V) :
    (makeFrame hm hn b y hi hc he).value (Pi.single ⟨0,hn⟩ 1) (b.equivFun w) = y w := by
  rw [Frame.value,Fintype.linearCombination_apply]
  conv_rhs => rw [← b.sum_repr w,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change b.equivFun w i • functional (y (b i)) (Pi.single ⟨0,hn⟩ 1) = _
  rw [functional_single]
  rfl

theorem makeFrame_initial {V : Type} [AddCommGroup V] [Module ℂ V]
    {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Module.Basis (Fin n) ℂ V} {y : V →ₗ[ℂ] E}
    {hi : Function.Injective y}
    {hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ E c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K E (R i) * Differential.deriv^[i.val] (y w)) = 0}
    (hb : GaloisProperties (makeFrame hm hn b y hi hc he) h χ)
    (hg : ClassicalImage r (makeFrame hm hn b y hi hc he))
    (hs : Even r → 2 < n) (w : V) (hw : w ≠ 0) :
    AlgebraicIndependent K
      (fun i : Fin (blockLength n r 0) => Differential.deriv^[i.val] (y w)) := by
  have heq := value_first (hm := hm) (hn := hn) (b := b) (y := y)
    (hi := hi) (hc := hc) (he := he) w
  have hy : y w ≠ 0 := (map_ne_zero_iff _ hi).mpr hw
  rw [← heq] at hy ⊢
  exact hb.classical_initial hg hy hs

theorem makeFrame_dependence {V : Type} [AddCommGroup V] [Module ℂ V]
    {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Module.Basis (Fin n) ℂ V} {y : V →ₗ[ℂ] E}
    {hi : Function.Injective y}
    {hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ E c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K E (R i) * Differential.deriv^[i.val] (y w)) = 0}
    (hb : GaloisProperties (makeFrame hm hn b y hi hc he) h χ)
    (hp : ∃ F, SeedPairing r (makeFrame hm hn b y hi hc he) F)
    (hev : Even r) (w : V) (hw : w ≠ 0) :
    ¬ AlgebraicIndependent K
      (fun i : Fin n => Differential.deriv^[i.val] (y w)) := by
  obtain ⟨F,hF⟩ := hp
  have heq := value_first (hm := hm) (hn := hn) (b := b) (y := y)
    (hi := hi) (hc := hc) (he := he) w
  have hy : y w ≠ 0 := (map_ne_zero_iff _ hi).mpr hw
  rw [← heq] at hy ⊢
  exact hb.orthogonal_dependence hF hev hy

end Abstract

open FifthComplex SeedScalarProductRankContinuation SeedFactorialContinuation
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 5000
local instance joiCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance joiDiffL : Differential L := ⟨CompanionJets.laurentD⟩

section
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance joiDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_initial (r : ℕ) (hr : 3 ≤ r) (w : LogSeries ℂ)
    (hw : w ∈ restoredProductSpace r) (hne : w ≠ 0)
    (hg : ClassicalImage r (ordinaryFrame r (by omega))) :
    AlgebraicIndependent K
      (fun i : Fin (blockLength ((r+1)^2/8) r 0) => Differential.deriv^[i.val] (realize w)) := by
  have hb := ordinary_galois r (by omega)
  unfold ordinaryFrame at hb hg
  have hs : Even r → 2 < ((r+1)^2/8) := by
    intro he
    have hr4 : 4 ≤ r := by obtain ⟨s,hs⟩ := he; omega
    have : 24 ≤ (r+1)^2 := by nlinarith
    omega
  exact makeFrame_initial hb hg hs ⟨w,hw⟩ (fun h => hne (congrArg Subtype.val h))

theorem ordinary_dependence (r : ℕ) (hr : 3 ≤ r) (w : LogSeries ℂ)
    (hw : w ∈ restoredProductSpace r) (hne : w ≠ 0)
    (hev : Even r) :
    ¬ AlgebraicIndependent K
      (fun i : Fin ((r+1)^2/8) => Differential.deriv^[i.val] (realize w)) := by
  have hb := ordinary_galois r (by omega)
  have hp := ordinary_seed_pairing r (by omega)
  unfold ordinaryFrame at hb hp
  exact makeFrame_dependence hb hp hev ⟨w,hw⟩ (fun h => hne (congrArg Subtype.val h))

end

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_initial (r : ℕ) (hr : 3 ≤ r) (w : LogSeries ℂ)
    (hw : w ∈ restoredAlternatingProductSpace r) (hne : w ≠ 0)
    (hg : ClassicalImage r (alternatingFrame r (by omega))) :
    AlgebraicIndependent K
      (fun i : Fin (blockLength (r^2/4) r 0) => Differential.deriv^[i.val] (realize w)) := by
  have hb := alternating_galois r (by omega)
  unfold alternatingFrame at hb hg
  have hs : Even r → 2 < (r^2/4) := by
    intro he
    have hr4 : 4 ≤ r := by obtain ⟨s,hs⟩ := he; omega
    have : 12 ≤ r^2 := by nlinarith
    omega
  exact makeFrame_initial hb hg hs ⟨w,hw⟩ (fun h => hne (congrArg Subtype.val h))

theorem alternating_dependence (r : ℕ) (hr : 3 ≤ r) (w : LogSeries ℂ)
    (hw : w ∈ restoredAlternatingProductSpace r) (hne : w ≠ 0)
    (hev : Even r) :
    ¬ AlgebraicIndependent K
      (fun i : Fin (r^2/4) => Differential.deriv^[i.val] (realize w)) := by
  have hb := alternating_galois r (by omega)
  have hp := alternating_seed_pairing r (by omega)
  unfold alternatingFrame at hb hp
  exact makeFrame_dependence hb hp hev ⟨w,hw⟩ (fun h => hne (congrArg Subtype.val h))

end

end
end BinomialPowerSums.SeedGalois
