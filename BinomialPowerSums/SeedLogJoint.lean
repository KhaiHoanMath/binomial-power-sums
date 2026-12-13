import BinomialPowerSums.SeedLogDerivative
import BinomialPowerSums.SeedLogHomogeneous

/-! # Joint independence of the first two seed jets

The Cartier splitting lemma separates a putative relation by total
degree in `f` and `f'`. Dividing a homogeneous block by the corresponding
power of `f` gives a polynomial relation for `f'/f`, which is already
known to be transcendental. This works for both families in every
exponent at least three.
-/

namespace BinomialPowerSums.LucasRelations

open Finset Filter CompanionJets Companions DifferentialBound
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {ι : Type} [Fintype ι] {f : ℤ⟦X⟧}

private theorem split_derivatives (hd : Digits f) (h0 : PowerSeries.constantCoeff f = 1)
    (ht : Transcendental (RatFunc ℂ) (complexSeries f))
    (e : ι → ℕ × ℕ) (P : ι → Polynomial ℤ)
    (hz : ∑ i, (P i : ℤ⟦X⟧) * (f^(e i).1 * (PowerSeries.derivative ℤ f)^(e i).2) = 0)
    (k : ℕ) : ∑ i, (if (e i).1 + (e i).2 = k then
      (P i : ℤ⟦X⟧) * (f^(e i).1 * (PowerSeries.derivative ℤ f)^(e i).2) else 0) = 0 := by
  let E (i : ι) := (e i).1 + (e i).2
  let L := univ.sup E
  let B := univ.sup fun i ↦ (P i).natDegree
  apply homogeneous_split ht h0 _ E (Nat.succ_pos L) _ hz k
  filter_upwards [hd,eventually_gt_atTop B] with p hp hb pp
  obtain ⟨A,hA,ha⟩ := hp pp
  let : Fact p.Prime := ⟨pp⟩
  let ρ := Int.castRingHom (ZMod p)
  let M := PowerSeries.map ρ
  let G := PowerSeries.expand p pp.ne_zero (M f)
  have hf : M f = (A : PowerSeries (ZMod p)) * G := ha
  have hg : M (PowerSeries.derivative ℤ f) = (A.derivative : PowerSeries (ZMod p)) * G := by
    have he := congrArg (PowerSeries.derivative (ZMod p)) ha
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_expand_zero pp,
      PowerSeries.derivative_coe, mul_zero, zero_add, mul_comm] at he
    exact (derivative_base_change ρ f).trans he
  let Q (i : ι) := (P i).map ρ * (A^(e i).1 * A.derivative^(e i).2)
  refine ⟨Q,?_,?_⟩
  · intro i
    have h1 : ((P i).map ρ).natDegree < p :=
      Polynomial.natDegree_map_le.trans_lt
        ((le_sup (f := fun i ↦ (P i).natDegree) (mem_univ i)).trans_lt hb)
    have h2 : A.derivative.natDegree ≤ p :=
      (Polynomial.natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA)
    have h3 : (A^(e i).1 * A.derivative^(e i).2).natDegree ≤ p * L := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]
      refine (Nat.add_le_add (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ h2)).trans ?_
      rw [← Nat.add_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (le_sup (f := E) (mem_univ i))
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [Nat.mul_succ, Nat.add_comm (p*L)]
    exact add_lt_add_of_lt_of_le h1 h3
  · intro i
    change (Q i : PowerSeries (ZMod p)) * PowerSeries.expand p pp.ne_zero (M (f ^ E i)) =
      M ((P i : ℤ⟦X⟧) * (f^(e i).1 * (PowerSeries.derivative ℤ f)^(e i).2))
    rw [map_pow M, map_pow]
    change (Q i : PowerSeries (ZMod p)) * G ^ E i = _
    rw [map_mul M, map_mul M, map_pow M, map_pow M, hf, hg]
    simp only [Q,E,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.polynomial_map_coe,
      pow_add, M, G]
    ring

private theorem block_zero {g : ℤ⟦X⟧} (ht : Transcendental (RatFunc ℂ) (complexSeries g))
    (hf : f ≠ 0) (e : ι → ℕ × ℕ) (hi : Function.Injective e) (P : ι → Polynomial ℤ)
    (j : ι) (hz : ∑ i, (if (e i).1 + (e i).2 = (e j).1 + (e j).2 then
      (P i : ℤ⟦X⟧) * (f^(e i).1 * (f*g)^(e i).2) else 0) = 0) : P j = 0 := by
  let k := (e j).1 + (e j).2
  let Q (i) := if (e i).1 + (e i).2 = k then P i else 0
  have hQ : ∑ i, (Q i : ℤ⟦X⟧) * g^(e i).2 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero k hf)
    rw [sum_mul,zero_mul]
    refine Eq.trans (sum_congr rfl ?_) hz
    intro i _
    by_cases he : (e i).1 + (e i).2 = k
    · rw [show Q i = P i from if_pos he, if_pos he, mul_pow, ← mul_assoc (f ^ _),
        ← pow_add, he]
      ring
    · rw [show Q i = 0 from if_neg he, if_neg he, Polynomial.coe_zero, zero_mul, zero_mul]
  have h := group_powers ht (fun i ↦ (e i).2) Q hQ (e j).2
  rw [sum_eq_single_of_mem j (mem_univ j)] at h
  · simpa [Q,k] using h
  · intro i _ hn
    by_cases he : (e i).2 = (e j).2
    · have hne : (e i).1 + (e i).2 ≠ k := by
        intro hh
        apply hn
        apply hi
        apply Prod.ext _ he
        unfold k at hh
        omega
      simp [Q,hne]
    · simp [he]

/-- A Lucas series without a first-order rational equation and its first
derivative are algebraically independent over the complex rational functions. -/
theorem Digits.joint (hd : Digits f) (h0 : PowerSeries.constantCoeff f = 1)
    (ho : ¬ HasRationalOrderAtMost 1 (PowerSeries.map (Int.castRingHom ℚ) f)) :
    AlgebraicIndependent (RatFunc ℂ) ![complexSeries f,complexSeries (PowerSeries.derivative ℤ f)] := by
  have ht : Transcendental (RatFunc ℂ) (complexSeries f) := hd.transcendental h0 ho
  have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one)
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  let g := a * PowerSeries.derivative ℤ f
  have hg : f * g = PowerSeries.derivative ℤ f := by unfold g; rw [← mul_assoc,ha,one_mul]
  have hlog : Transcendental (RatFunc ℂ) (complexSeries g) := by
    have he : complexSeries (PowerSeries.derivative ℤ f) / complexSeries f = complexSeries g := by
      rw [← hg, map_mul, mul_comm, mul_div_cancel_right₀ _ (hu.map complexSeries).ne_zero]
    rw [← he]
    change Transcendental (RatFunc ℂ)
      (((PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.derivative ℤ f) : ℂ⟦X⟧) : LaurentSeries ℂ) /
        (PowerSeries.map (Int.castRingHom ℂ) f : LaurentSeries ℂ))
    rw [derivative_base_change]
    exact hd.log_transcendental h0 ho
  by_contra hn
  obtain ⟨d,e,hi,P,⟨j,hj⟩,he⟩ := descend_pair f (PowerSeries.derivative ℤ f) hn
  apply hj
  apply block_zero hlog hu.ne_zero e hi P j
  rw [hg]
  exact split_derivatives hd h0 ht e P he _

private theorem integer_series_map (R : Type) [CommRing R] (u : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom R) (PowerSeries.mk u) =
      PowerSeries.mk (fun n ↦ (u n : R)) := by
  ext n
  simp

private theorem pair_jet (u : ℕ → ℤ) (hd : Digits (PowerSeries.mk u))
    (h0 : u 0 = 1)
    (ho : ¬ HasRationalOrderAtMost 1 (PowerSeries.mk fun n ↦ (u n : ℚ))) :
    AlgebraicIndependent (RatFunc ℂ) (fun i : Fin 2 ↦ jet (fun n ↦ (u n : ℚ)) i.val) := by
  have h := hd.joint (by simpa using h0) (by rwa [integer_series_map])
  convert! h using 1
  funext i
  fin_cases i
  · change jet (fun n ↦ (u n : ℚ)) 0 =
      (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk u) : LaurentSeries ℂ)
    simp [jet,integer_series_map]
  · change jet (fun n ↦ (u n : ℚ)) 1 =
      (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.derivative ℤ (PowerSeries.mk u)) :
        LaurentSeries ℂ)
    simp [jet,derivative_base_change,integer_series_map]

theorem ordinary_first_two (r : ℕ) (hr : 3 ≤ r) :
    AlgebraicIndependent (RatFunc ℂ) (fun i : Fin 2 ↦ jet (fun n ↦ (ordinary r n : ℚ)) i.val) := by
  let u : ℕ → ℤ := fun n ↦ ordinary r n
  have hd : Digits (PowerSeries.mk u) := by
    unfold Digits
    simp_rw [integer_series_map]
    exact ordinary_digits (by omega : 0 < r)
  have ho : ¬ HasRationalOrderAtMost 1 (PowerSeries.mk fun n ↦ (u n : ℚ)) := by
    simpa [u] using ordinary_no_order_one hr
  simpa [u] using pair_jet u hd (by simp [u]) ho

theorem alternating_first_two (r : ℕ) (hr : 3 ≤ r) :
    AlgebraicIndependent (RatFunc ℂ) (fun i : Fin 2 ↦ jet (fun n ↦ (alternating r n : ℚ)) i.val) := by
  let u : ℕ → ℤ := fun n ↦ alternating r n
  have hd : Digits (PowerSeries.mk u) := by
    unfold Digits
    simp_rw [integer_series_map]
    exact alternating_digits (by omega : 0 < r)
  exact pair_jet u hd (by simp [u]) (alternating_no_order_one hr)

/-- The first two entries of the proposed seed row in §12 are independent
for every label without further hypotheses. -/
theorem seed_first_two (f : Label) :
    AlgebraicIndependent (RatFunc ℂ) (fun i : Fin 2 ↦ jet (f.companion f.seedIndex) i.val) := by
  cases f with
  | ordinary s =>
    change AlgebraicIndependent (RatFunc ℂ) (fun i : Fin 2 ↦ jet (ordinaryCompanion (s+3) 0) i.val)
    rw [show ordinaryCompanion (s+3) 0 = (fun n ↦ (ordinary (s+3) n : ℚ)) by ext n; simp]
    exact ordinary_first_two _ (by omega)
  | alternating s =>
    change AlgebraicIndependent (RatFunc ℂ) (fun i : Fin 2 ↦ jet (alternatingCompanion (s+3) 0) i.val)
    rw [show alternatingCompanion (s+3) 0 = (fun n ↦ (alternating (s+3) n : ℚ)) by ext n; simp]
    exact alternating_first_two _ (by omega)

end
end BinomialPowerSums.LucasRelations
