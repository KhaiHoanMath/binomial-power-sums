import BinomialPowerSums.SeedPairCriterion
import BinomialPowerSums.SeedLogTransfer

/-! # Homogeneous splitting by Cartier extraction

Each derivative of a Lucas seed reduces to a polynomial of degree at
most `p` times the same expanded seed. Thus a product of total degree
`e` has the expanded `e`-th power as its series factor. A relation
among such products splits by total degree because the seed itself is
transcendental. This requires only bounded degrees after extraction.
-/

namespace BinomialPowerSums.LucasRelations
open Finset Polynomial Filter
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {ι : Type} [Fintype ι] {f : ℤ⟦X⟧}

/-- For a transcendental series, the coefficient of each power vanishes
separately even when the same exponent occurs several times. -/
theorem group_powers (ht : Transcendental (RatFunc ℂ) (complexSeries f))
    (e : ι → ℕ) (P : ι → ℤ[X]) (hz : ∑ i, (P i : ℤ⟦X⟧) * f ^ e i = 0) (k : ℕ) :
    ∑ i, (if e i = k then P i else 0) = 0 := by
  let ρ := Int.castRingHom ℂ
  let c := algebraMap ℂ[X] (RatFunc ℂ)
  let φ : ℤ[X] →+* RatFunc ℂ := c.comp (Polynomial.mapRingHom ρ)
  have hφ : Function.Injective φ := (RatFunc.algebraMap_injective ℂ).comp
    (Polynomial.map_injective ρ (show Function.Injective ρ from Int.cast_injective))
  have hm (p : ℤ[X]) :
      algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (φ p) = complexSeries (p : ℤ⟦X⟧) := by
    change ((p.map ρ : RatFunc ℂ) : LaurentSeries ℂ) =
      ((PowerSeries.map ρ (p : ℤ⟦X⟧) : ℂ⟦X⟧) : LaurentSeries ℂ)
    rw [← RatFunc.coe_coe, polynomial_map_coe]
  let Q : Polynomial (RatFunc ℂ) := ∑ i, C (φ (P i)) * X ^ e i
  have hQ : Q = 0 := by
    apply (transcendental_iff.mp ht) Q
    have hh := congrArg complexSeries hz
    simp only [map_sum, map_mul, map_pow, map_zero] at hh
    simpa only [Q, map_sum, map_mul, map_pow, aeval_X, aeval_C, hm] using hh
  have hc := congrArg (fun p : Polynomial (RatFunc ℂ) ↦ p.coeff k) hQ
  apply hφ
  simpa [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, eq_comm, apply_ite φ]
    using hc

section

variable {κ : Type} [DecidableEq κ]

/-- In a polynomial linear combination of these series, each group of
terms with the same index must have zero total coefficient. -/
def IndependentCoefficients (u : κ → ℤ⟦X⟧) : Prop :=
  ∀ {J : Type} [Fintype J] (e : J → κ) (P : J → ℤ[X]),
    (∑ i, (P i : ℤ⟦X⟧) * u (e i) = 0) → ∀ k : κ, ∑ i, (if e i = k then P i else 0) = 0

set_option maxHeartbeats 800000 in
private theorem scalar_constraint {u : κ → ℤ⟦X⟧} (ht : IndependentCoefficients u)
    (e : ι → κ) (k : κ) {D : ℕ} (hD : 0 < D) (v : ι × Fin D → ℤ)
    (hv : ∀ n, ∑ t,
      PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ t.2.val * u (e t.1)) * v t = 0) :
    ∑ t, (if t.2 = (⟨0,hD⟩ : Fin D) then (if e t.1 = k then (1:ℤ) else 0) else 0) * v t = 0 := by
  let Q (t : ι × Fin D) := C (v t) * X ^ t.2.val
  have hQ : ∑ t, (Q t : ℤ⟦X⟧) * u (e t.1) = 0 := by
    ext n
    rw [map_sum,map_zero]
    refine Eq.trans (sum_congr rfl ?_) (hv n)
    intro t _
    unfold Q
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      mul_assoc, PowerSeries.coeff_C_mul, mul_comm]
  have he := ht (fun t ↦ e t.1) Q hQ k
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) he
  simp only [finsetSum_coeff, coeff_zero] at hc
  refine Eq.trans (sum_congr rfl ?_) hc
  intro t _
  have ht0 : t.2 = (⟨0,hD⟩ : Fin D) ↔ t.2.val = 0 := Fin.ext_iff
  by_cases h : e t.1 = k <;> simp [h, Q, ht0, coeff_X_pow, eq_comm]

/-- A relation among the `F i` splits by the index of the expanded
series factor in their reductions modulo large primes. -/
theorem split_by_index {u : κ → ℤ⟦X⟧} (ht : IndependentCoefficients u)
    (h0 : ∀ k, PowerSeries.constantCoeff (u k) = 1) (F : ι → ℤ⟦X⟧) (e : ι → κ)
    {D : ℕ} (hD : 0 < D)
    (hd : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∃ Q : ι → Polynomial (ZMod p),
      (∀ i, (Q i).natDegree < p*D) ∧ ∀ i, (Q i : PowerSeries (ZMod p)) *
      PowerSeries.expand p hp.ne_zero (PowerSeries.map (Int.castRingHom (ZMod p)) (u (e i))) =
        PowerSeries.map (Int.castRingHom (ZMod p)) (F i))
    (hz : ∑ i, F i = 0) (k : κ) : ∑ i, (if e i = k then F i else 0) = 0 := by
  ext b
  rw [map_zero]
  apply lift_vanishing
  let A (n : ℕ) (t : ι × Fin D) :=
    PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ t.2.val * u (e t.1))
  let w (t : ι × Fin D) := if t.2 = (⟨0,hD⟩ : Fin D) then
    (if e t.1 = k then (1:ℤ) else 0) else 0
  have hw := linear_transfer_int A w (scalar_constraint ht e k hD)
  filter_upwards [hw,hd,eventually_gt_atTop b] with p hp hq hb pp
  let : Fact p.Prime := ⟨pp⟩
  let ρ := Int.castRingHom (ZMod p)
  let M := PowerSeries.map ρ
  let G (i : ι) := M (u (e i))
  obtain ⟨Q,hQ,he⟩ := hq pp
  have heq (i) : (Q i : PowerSeries (ZMod p)) * PowerSeries.expand p pp.ne_zero (G i) =
      M (F i) := he i
  have hG (i) : PowerSeries.constantCoeff (G i) = 1 := by
    have h := PowerSeries.coeff_map ρ 0 (u (e i))
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff,
      h0,map_one] at h
    exact h
  have hsum : ∑ i, (Q i : PowerSeries (ZMod p)) * PowerSeries.expand p pp.ne_zero (G i) = 0 := by
    simp_rw [heq, ← map_sum, hz, map_zero]
  obtain ⟨v,hv,hv0⟩ := seed_cartier pp.pos hb G Q hG hQ hsum
  have h := hp pp v (by
    intro n
    refine Eq.trans (sum_congr rfl ?_) (hv n)
    intro t _
    have hx := PowerSeries.coeff_map ρ n ((PowerSeries.X : ℤ⟦X⟧) ^ t.2.val * u (e t.1))
    rw [map_mul, map_pow, PowerSeries.map_X] at hx
    exact congrArg (· * v t) hx.symm)
  rw [Fintype.sum_prod_type] at h
  rw [map_sum,Int.cast_sum]
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  rw [sum_eq_single_of_mem (⟨0,hD⟩ : Fin D) (mem_univ _)]
  · rw [hv0 i hD,heq]
    by_cases hi : e i = k <;> simp [w,hi,M,PowerSeries.coeff_map,ρ]
  · intro j _ hj
    simp [w,hj]

end

/-- A relation among the `F i` splits by the exponent of the expanded
seed factor in their reductions modulo large primes. -/
theorem homogeneous_split (ht : Transcendental (RatFunc ℂ) (complexSeries f))
    (h0 : PowerSeries.constantCoeff f = 1) (F : ι → ℤ⟦X⟧) (e : ι → ℕ)
    {D : ℕ} (hD : 0 < D)
    (hd : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∃ Q : ι → Polynomial (ZMod p),
      (∀ i, (Q i).natDegree < p*D) ∧ ∀ i, (Q i : PowerSeries (ZMod p)) *
      PowerSeries.expand p hp.ne_zero (PowerSeries.map (Int.castRingHom (ZMod p)) (f ^ e i)) =
        PowerSeries.map (Int.castRingHom (ZMod p)) (F i))
    (hz : ∑ i, F i = 0) (k : ℕ) : ∑ i, (if e i = k then F i else 0) = 0 := by
  have hx : IndependentCoefficients (fun n ↦ f^n) :=
    fun a P h j ↦ group_powers ht a P h j
  exact split_by_index hx (by intro n; simp [h0]) F e hD hd hz k

end
end BinomialPowerSums.LucasRelations
