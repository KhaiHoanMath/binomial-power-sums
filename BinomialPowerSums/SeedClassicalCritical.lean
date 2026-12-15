import BinomialPowerSums.SeedClassical
import BinomialPowerSums.SeedDualLog

/-!
# A polynomial criterion for the classical images

At one point c, test the leading and penultimate coefficients of a
polynomial annihilator of the seed of order n. A simple leading zero
and the indicial root (r−3)/2 suffice to construct rank-one variation.
Fullness then follows from the unipotent irreducibility criteria.
-/

namespace BinomialPowerSums.SeedGalois

open ComplexSeed SeedJordan UnipotentOrbit
open FifthComplex (K L)
open scoped Differential RatFunc Polynomial PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- An order n differential equation for the given series. Its leading
coefficient has a simple root at c. The last equality prescribes the
indicial exponent beyond the automatic roots 0 through n−2. -/
def CriticalEquation (u : ℕ → ℂ) (r n : ℕ) (c : ℂ) : Prop :=
  ∃ P : Fin (n+1) → ℂ[X],
    (∑ j, (P j : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[j.val] (PowerSeries.mk u)) = 0 ∧
    (P (Fin.last n)).eval c = 0 ∧
    (P (Fin.last n)).derivative.eval c ≠ 0 ∧
    (P ⟨n-1,by omega⟩).eval c +
      (P (Fin.last n)).derivative.eval c * (((r:ℂ)-3)/2 - ((n:ℂ)-1)) = 0

theorem CriticalEquation.variation {G : Type} [Field G] [Algebra K G] [Algebra ℂ G]
    [Differential G] [IsScalarTower ℂ K G] [DifferentialAlgebra K G]
    {r n : ℕ} {u : ℕ → ℂ} {c : ℂ} (hp : CriticalEquation u r n c)
    (hr : 3 ≤ r) (hn : r-1 ≤ n)
    (B : Frame n G) (hm : Least u n) (hb : B.D = connection hm) :
    RankOneVariation B.image := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨P,hu,h0,h1,hi⟩ := hp
  refine SeedDual.critical_variation B u hm hb P c h0 h1 r hr (by omega) ?_ ?_
  · rw [Nat.cast_succ,add_sub_cancel_right] at hi
    exact hi
  · have h := congrArg PrimeJet.emb hu
    rw [map_sum,map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [map_mul,Algebra.smul_def]
    change (((P i : K) : L) * _) = _
    rw [← RatFunc.coe_coe]
    rfl

open FifthComplex
local instance criticalCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance criticalDiffL : Differential L := ⟨CompanionJets.laurentD⟩

variable {r : ℕ} {c : ℂ}

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance criticalDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

variable (hr : 3 ≤ r) (hp : CriticalEquation (ordinarySeries r) r ((r+1)^2/8) c)
include hr hp

theorem ordinary_critical_variation :
    RankOneVariation (ordinaryFrame r (by omega)).image := by
  have hn : r-1 ≤ (r+1)^2/8 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have he : r-1+1 = r := by omega
    nlinarith [sq_nonneg ((r:ℤ)-3)]
  exact hp.variation hr hn _ (ordinary_least r (by omega)) rfl

theorem ordinary_classical_of_critical
    (hm : MixedIrreducible (ordinaryFrame r (by omega)).image) :
    ClassicalImage r (ordinaryFrame r (by omega)) :=
  (ordinary_image_iff_mixed r _ hr hm).mpr (ordinary_critical_variation hr hp)

theorem ordinary_classical_of_critical_small (hs : r ≤ 12) :
    ClassicalImage r (ordinaryFrame r (by omega)) :=
  (ordinary_image_iff_small r _ hs).mpr (ordinary_critical_variation hr hp)

theorem ordinary_classical_of_critical_prime {p : ℕ} (h : Nat.Prime p) (he : r+1 = 4*p) :
    ClassicalImage r (ordinaryFrame r (by omega)) :=
  (ordinary_image_iff_prime r _ h he).mpr (ordinary_critical_variation hr hp)


/-- Two nearby prime factors of the degree also suffice. For example,
the degrees for r = 4p and r = 4p−2 are p(2p+1) and p(2p−1). -/
theorem ordinary_classical_of_critical_semiprime {p q : ℕ}
    (h : Nat.Prime p) (h' : Nat.Prime q) (he : (r+1)^2/8 = p*q)
    (hp' : p ≤ r-2) (hq : q ≤ r-2) :
    ClassicalImage r (ordinaryFrame r (by omega)) := by
  refine (ordinary_image_iff r (by omega) ?_).mpr (ordinary_critical_variation hr hp)
  apply (ordinary_galois r _).ordinary_unipotents_of_divisors (by omega)
  intro s d hd hl
  rw [he] at hd hl
  by_cases hpd : p ∣ d
  · obtain ⟨k,hk'⟩ := hpd
    rw [hk'] at hd hl ⊢
    rcases (Nat.dvd_prime h').mp (Nat.dvd_of_mul_dvd_mul_left h.pos hd) with hk | hk
    · rw [hk,mul_one]
      exact hp'
    · rw [hk] at hl
      exact (lt_irrefl _ hl).elim
  exact (Nat.le_of_dvd h'.pos ((h.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd)).trans hq

omit hr hp in
private theorem no_summand_28 (s : Finset (Fin 28)) :
    (∑ j ∈ s, ordinaryHeight j) ≠ 35 := by
  classical
  let f (k : ℕ) := if Even k ∧ ∃ j ∈ s, j.val = k then 27 - 2*k else 0
  have he : (∑ j ∈ s, ordinaryHeight j) = ∑ k ∈ Finset.range 28, f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    conv_lhs => rw [show s = Finset.univ.filter (· ∈ s) by ext; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have h : (∃ i ∈ s, i.val = j.val) ↔ j ∈ s := by simp [Fin.ext_iff.symm]
    simp only [f,h,ordinaryHeight]
    split_ifs <;> first | rfl | tauto
  have hs : (∑ k ∈ Finset.range 14, f k) = ∑ k ∈ Finset.range 28, f k := by
    apply Finset.sum_subset (Finset.range_mono (by decide))
    intro i _ hi
    simp only [Finset.mem_range] at hi
    unfold f
    split <;> omega
  rw [he,← hs]
  norm_num [Finset.sum_range_succ,f,Nat.even_iff]
  split_ifs <;> decide

/-- For these further exponents every possible dimension of a proper
summand is shorter than the longest block. In degree 105, the sole
large proper divisor 35 is excluded by the block lengths themselves. -/
theorem ordinary_classical_of_critical_additional
    (hs : r = 18 ∨ r = 20 ∨ r = 26 ∨ r = 28 ∨ r = 44) :
    ClassicalImage r (ordinaryFrame r (by omega)) := by
  refine (ordinary_image_iff r (by omega) ?_).mpr (ordinary_critical_variation hr hp)
  apply (ordinary_galois r _).ordinary_unipotents_of_divisors (by omega)
  intro s d hd hl
  have he : r = 28 → d ≠ 35 := by
    rintro rfl
    exact no_summand_28 _
  have H : ∀ k : Fin ((r+1)^2/8), k.val ∣ (r+1)^2/8 →
      (r = 28 → k.val ≠ 35) → k.val ≤ r-2 := by
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide
  exact H ⟨d,hl⟩ hd he

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

variable (hr : 3 ≤ r) (hp : CriticalEquation (alternatingSeries r) r (r^2/4) c)
include hr hp

theorem alternating_critical_variation :
    RankOneVariation (alternatingFrame r (by omega)).image := by
  have hn : r-1 ≤ r^2/4 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega)]
  exact hp.variation hr hn _ (alternating_least r (by omega)) rfl

theorem alternating_classical_of_critical
    (hm : MixedIrreducible (alternatingFrame r (by omega)).image) :
    ClassicalImage r (alternatingFrame r (by omega)) :=
  (alternating_image_iff_mixed r _ hr hm).mpr (alternating_critical_variation hr hp)

theorem alternating_classical_of_critical_small (hs : r ≤ 6) :
    ClassicalImage r (alternatingFrame r (by omega)) :=
  (alternating_image_iff_small r _ hs).mpr (alternating_critical_variation hr hp)

theorem alternating_classical_of_critical_prime {p : ℕ} (h : Nat.Prime p) (he : r = 2*p) :
    ClassicalImage r (alternatingFrame r (by omega)) :=
  (alternating_image_iff_prime r _ h he).mpr (alternating_critical_variation hr hp)

end Alternating

end
end BinomialPowerSums.SeedGalois
