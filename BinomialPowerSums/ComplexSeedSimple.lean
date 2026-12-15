import BinomialPowerSums.ComplexSeedEuler
import BinomialPowerSums.ComplexSeedSpan
import BinomialPowerSums.ComplexSeedCyclic
import BinomialPowerSums.SeedSharpOrders

/-! # Absolute simplicity of both seed modules

For every nonzero vector in the span of the first m derivatives,
clear the poles of its coefficients to obtain a Taylor series. A
dependence on its first m derivatives would supply a second Euler row
of order less than m. Two-way propagation excludes the composition.
Independence descends through the scaling, so the original vector
generates the entire module over ℂ(z).
-/

namespace BinomialPowerSums.ComplexSeed

open PeriodSubquotient SeedPropagation.Descent SeedJetCommon DifferentialBound
  SeedFactorialContinuation SeedScalarTaylorContinuation
open scoped PowerSeries LaurentSeries RatFunc Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

variable {u : ℕ → ℂ} {m : ℕ}

private theorem jet_zero (v : ℕ → ℂ) (h : jet v 0 = 0) : v = 0 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk v) = 0 at h
  rw [map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] at h
  funext n
  simpa using congrArg (PowerSeries.coeff n) h

/-- Every nonzero vector in the initial span is cyclic, even before
assuming that the span is stable. -/
theorem vector_independent (h : NoFactorization (constantSeries u) m)
    (x : L) (hx : x ∈ spanJets u m) (hne : x ≠ 0) :
    LinearIndependent K (fun i : Fin m => (ambient.deriv^[i.val]) x) := by
  obtain ⟨R,hR⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  have hr : ∃ i, R i ≠ 0 := by
    by_contra! hz
    apply hne
    rw [← hR]
    simp [hz,Algebra.smul_def]
  obtain ⟨c,_,d,P,hP,hp,he⟩ := scaled u R hr
  change jet (output P u) 0 = c • ∑ i,R i • jet u i.val at he
  rw [hR] at he
  apply independent_of_scaled ambient x c
  simp_rw [← he,iterate_jet]
  by_contra hd
  obtain ⟨S,hS,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  obtain ⟨b,_,e,Q,hQ,hq,hy⟩ := scaled (output P u) S ⟨i,hi⟩
  change jet (output Q (output P u)) 0 = b • ∑ i,S i • jet (output P u) i.val at hy
  rw [hS,Algebra.smul_def,mul_zero] at hy
  apply h Q P hQ hP hq hp
  rw [action_output, action_output, jet_zero _ hy, map_zero]

/-- An arbitrary pair of nonzero rational differential rows of length m
cannot kill the seed in succession. Coefficients in the inner row are
differentiated by the actual Laurent derivation. -/
theorem composition_ne (h : NoFactorization (constantSeries u) m)
    (R S : Fin m → K) (hr : ∃ i, R i ≠ 0) (hs : ∃ i, S i ≠ 0)
    (hi : LinearIndependent K (fun i : Fin m => jet u i.val)) :
    (∑ j, S j • (ambient.deriv^[j.val]) (∑ i, R i • jet u i.val)) ≠ 0 := by
  let x := ∑ i, R i • jet u i.val
  have hx : x ∈ spanJets u m :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (jet_mem i.isLt)
  obtain ⟨i,hi'⟩ := hr
  have hn : x ≠ 0 := fun hz => hi' (Fintype.linearIndependent_iff.mp hi R hz i)
  obtain ⟨j,hj⟩ := hs
  exact fun hz => hj (Fintype.linearIndependent_iff.mp (vector_independent h x hx hn) S hz j)

def Least (u : ℕ → ℂ) (m : ℕ) : Prop :=
  IsLeast {k | ∃ R : Fin (k+1) → K, (∃ i,R i ≠ 0) ∧ (∑ i,R i • jet u i.val) = 0} m

/-- The derivative module of the given Taylor series over ℂ(z). -/
def moduleOf (hm : Least u m) : Connection K (spanJets u m) :=
  ambient.restrict _ (stable hm)

theorem simple (hm : Least u m) (hp : 0 < m) (h : NoFactorization (constantSeries u) m) :
    (moduleOf hm).Simple :=
  simple_of_cyclic ambient (stable hm) hp (finrank_spanJets hm) (vector_independent h)

theorem least_of_rational {a : ℕ → ℚ}
    (h : IsLeast {k | HasComplexOrderAtMost k (PowerSeries.mk a)} m)
    (ha : ∀ n, (a n : ℂ) = u n) : Least u m := by
  have he : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk a) = PowerSeries.mk u := by
    ext n
    simp [ha]
  simp only [HasComplexOrderAtMost,he] at h
  exact h

/-- The ordinary seed in the original variable. -/
abbrev ordinarySeries (r : ℕ) (n : ℕ) : ℂ := (ordinary r n : ℂ)
/-- The normalized alternating seed in the original variable. -/
abbrev alternatingSeries (r : ℕ) (n : ℕ) : ℂ := (alternating r n : ℂ)

variable (r : ℕ) (hr : 2 ≤ r)
include hr

theorem ordinary_least : Least (ordinarySeries r) ((r+1)^2/8) :=
  least_of_rational (SeedSharp.ordinary_least_complex r hr) (fun n => by simp [ordinarySeries])

theorem alternating_least : Least (alternatingSeries r) (r^2/4) :=
  least_of_rational (SeedSharp.alternating_least_complex r hr) (fun n => by simp [alternatingSeries])

theorem ordinary_simple : (moduleOf (ordinary_least r hr)).Simple :=
  simple (ordinary_least r hr) (Nat.div_pos (by nlinarith) (by decide))
    (complex_ordinary_series r hr)

theorem alternating_simple : (moduleOf (alternating_least r hr)).Simple :=
  simple (alternating_least r hr) (Nat.div_pos (by nlinarith) (by decide))
    (complex_alternating_series r hr)

theorem ordinary_irreducible (R S : Fin ((r+1)^2/8) → K)
    (hr' : ∃ i, R i ≠ 0) (hs : ∃ i, S i ≠ 0) :
    (∑ j, S j • (ambient.deriv^[j.val]) (∑ i, R i • jet (ordinarySeries r) i.val)) ≠ 0 :=
  composition_ne (complex_ordinary_series r hr) R S hr' hs (independent (ordinary_least r hr))

theorem alternating_irreducible (R S : Fin (r^2/4) → K)
    (hr' : ∃ i, R i ≠ 0) (hs : ∃ i, S i ≠ 0) :
    (∑ j, S j • (ambient.deriv^[j.val]) (∑ i, R i • jet (alternatingSeries r) i.val)) ≠ 0 :=
  composition_ne (complex_alternating_series r hr) R S hr' hs (independent (alternating_least r hr))

end
end BinomialPowerSums.ComplexSeed
