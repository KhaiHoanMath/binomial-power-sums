import BinomialPowerSums.LucasFamilyMonomials
import BinomialPowerSums.SeedSliceBound
import BinomialPowerSums.CompanionJetsGroup
import BinomialPowerSums.PrimeJetFranelBoundary
import Mathlib.Data.Nat.Choose.Bounds

/-! # Simultaneous algebraic independence of both seed families

For ordinary powers, the Franel upper barrier and a central-binomial
lower bound control the dominant radius. For alternating powers, the
odd Fourier slices give the upper bound, and the limiting ratio gives
the exact radius. The spectral separation lemma now distinguishes every
pair of labels. Applying the Lucas criterion to arbitrary finite
subfamilies proves the assertion including all exponents at once.
-/

namespace BinomialPowerSums.LucasRelations
open Finset Filter Topology PowerSeries CompanionJets Spectra TorusSymbol
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Bound the extra powers by the whole row, retaining the cubic sum. -/
theorem ordinary_upper {r : ℕ} (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (ordinary r n : ℝ) ≤ C * ((2:ℝ)^r)^n / ((n:ℝ)+1) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro n
  have h : ordinary r n ≤ (2^(r-3))^n * ordinary 3 n := by
    unfold ordinary
    rw [mul_sum,← pow_mul,Nat.mul_comm (r-3),pow_mul]
    apply sum_le_sum
    intro k _
    conv_lhs => rw [show r = r-3+3 by omega,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_two_pow n k) (r-3))
  have hf : (ordinary 3 n:ℝ)/8^n ≤ 1/((n:ℝ)+1) := (PrimeJet.franel_bounds n).2
  have hD : (2:ℝ)^r = 2^(r-3)*8 := by
    conv_lhs => rw [show r = r-3+3 by omega,pow_add]
    norm_num
  calc
    (ordinary r n : ℝ) ≤ ((2:ℝ)^(r-3))^n * (ordinary 3 n :ℝ) := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity : 0<(8:ℝ)^n)).mp hf) (by positivity)
    _ = 1*((2:ℝ)^r)^n / ((n:ℝ)+1) := by rw [hD,mul_pow]; ring

private theorem ordinary_lower (r n : ℕ) : (2^r)^n ≤ (n+1)^r * ordinary r n := by
  have hm : 2^n ≤ (n+1)*n.choose (n/2) := by
    rw [← Nat.sum_range_choose]
    simpa [Nat.mul_comm] using (sum_le_sum (s := range (n+1)) (fun i _ ↦ Nat.choose_le_middle i n))
  have hmid : n.choose (n/2)^r ≤ ordinary r n :=
    single_le_sum (f := fun i ↦ n.choose i^r) (fun i _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
  calc
    _ = (2^n)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((n+1)*n.choose (n/2))^r := Nat.pow_le_pow_left hm _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hmid

/-- Beyond the ordinary radius even the middle term contradicts
convergence to zero. -/
theorem ordinary_outside (r : ℕ) {x : ℝ} (hx : 1 < (2:ℝ)^r * x) :
    ¬ Summable (fun n : ℕ ↦ (ordinary r n:ℝ) * x^n) := by
  intro hs
  let q := ((2:ℝ)^r*x)⁻¹
  have hx' : 0 < x := pos_of_mul_pos_right (zero_lt_one.trans hx) (by positivity)
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans hx)
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ hx
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one r hq.le hq'
  have hlim := (ht.const_mul ((2:ℝ)^r)).mul hs.tendsto_atTop_zero
  rw [mul_zero] at hlim
  obtain ⟨n,hn,hlt⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1))).exists
  have hnat : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlo : ((2:ℝ)^r)^n ≤ ((n:ℝ)+1)^r * (ordinary r n:ℝ) := by
    exact_mod_cast ordinary_lower r n
  have hgap := hlo.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ)+1 ≤ 2*n) r) (by positivity))
  apply hlt.not_ge
  calc
    1 = ((2:ℝ)^r)^n * (q^n*x^n) := by
      rw [← mul_pow,← mul_pow,show (2:ℝ)^r*(q*x) = 1 by unfold q; field_simp,one_pow]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ q^n*x^n)).trans_eq (by
      rw [mul_pow]; ring)

private theorem radius_of_upper (u : ℕ → ℝ) (h0 : u 0 = 1) (hu : ∀ n, 0 ≤ u n)
    {D : ℝ} (hd : 0 < D) (hub : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, u n ≤ C * D^n / ((n:ℝ)+1))
    (hout : ∀ x : ℝ, 1 < D*x → ¬ Summable (fun n ↦ u n * x^n)) :
    RadiusBounds (PowerSeries.mk u) D⁻¹ := by
  obtain ⟨C,hC,hup⟩ := hub
  refine ⟨inv_pos.mpr hd,⟨fun n ↦ by rw [coeff_mk]; exact hu n, by rw [coeff_mk,h0]⟩,⟨C,hC,?_⟩,?_⟩
  · intro n
    rw [coeff_mk,inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos hd _)]
    exact (hup n).trans_eq (by ring)
  · intro x hx
    rw [inv_eq_one_div,div_lt_iff₀ hd,mul_comm x D] at hx
    simpa only [Converges,coeff_mk] using hout x hx

private def tag : Label → Bool × ℕ
  | .ordinary s => (false,s+3)
  | .alternating s => (true,s+3)

private theorem tag_inj : Function.Injective tag := by
  intro i j
  cases i <;> cases j <;> simp [tag]

private theorem tag_mem (f : Label) : 3 ≤ (tag f).2 := by cases f <;> simp [tag]

def seedRadius (f : Label) : ℝ := (leadingValue (tag f))⁻¹

theorem seedRadius_injective : Function.Injective seedRadius :=
  fun i j h ↦ tag_inj (leadingValue_injOn (tag_mem i) (tag_mem j) (inv_injective h))

theorem seed_bounds (f : Label) :
    RadiusBounds (PowerSeries.map (Int.castRingHom ℝ) (seed f)) (seedRadius f) := by
  cases f with
  | ordinary s =>
    have hm : PowerSeries.map (Int.castRingHom ℝ) (seed (.ordinary s)) =
        PowerSeries.mk fun n ↦ (ordinary (s+3) n : ℝ) := by ext n; simp [seed]
    rw [hm,show seedRadius (.ordinary s) = ((2:ℝ)^(s+3))⁻¹ by
      simp [seedRadius,tag,leadingValue,ordinaryValue,angle]]
    exact radius_of_upper _ (by simp) (fun n ↦ by positivity) (by positivity)
      (ordinary_upper (by omega : 3 ≤ s+3)) (fun _ hx ↦ ordinary_outside (s+3) hx)
  | alternating s =>
    have hm : PowerSeries.map (Int.castRingHom ℝ) (seed (.alternating s)) =
        PowerSeries.mk fun n ↦ (alternating (s+3) n : ℝ) := by ext n; simp [seed]
    rw [hm]
    exact radius_of_upper _ (by simp) (fun n ↦ by
      exact_mod_cast (alternating_pos (by omega : 2 ≤ s+3) n).le)
      (alternatingValue_pos (s+3) ⟨0,by omega⟩) (alternating_upper (by omega : 3 ≤ s+3))
      (fun _ hx ↦ alternating_outside (by omega : 3 ≤ s+3) hx)

/-- Any finite list of distinct ordinary and alternating seeds of
exponents at least three is algebraically independent over ℂ(z). -/
theorem seed_family_independent {ι : Type} [Fintype ι] {F : ι → Label}
    (hi : Function.Injective F) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ series ((F i).companion (F i).seedIndex)) := by
  simpa only [complexSeries_seed] using
    independent_of_distinct_radii (f := fun i ↦ seed (F i)) (R := fun i ↦ seedRadius (F i))
      (fun i ↦ seed_digits (F i)) (fun i ↦ seed_constant (F i))
      (fun i ↦ seed_bounds (F i)) (seedRadius_injective.comp hi)

/-- The simultaneous seed assertion of Theorem 1.5, for both families
and all exponents at least three. -/
theorem seeds_independent :
    AlgebraicIndependent (RatFunc ℂ) (fun f : Label ↦ series (f.companion f.seedIndex)) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  exact seed_family_independent (F := fun i : s ↦ i.val) Subtype.val_injective

end
end BinomialPowerSums.LucasRelations
