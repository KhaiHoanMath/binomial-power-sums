import BinomialPowerSums.OrdinaryCriticalSpectrum
import BinomialPowerSums.SeedMixtureBlocks
import BinomialPowerSums.LucasFamilySeeds

/-!
# A regular scalar equation away from the reciprocal spectrum

The operator obtained from the least-width recurrence can have order
larger than the least differential order. Its leading column, however,
has no extra factors away from zero. Thus at every nonzero point inside
the disk bounded by the dominant singularity this larger equation is
regular. We keep the stronger complement of the entire spectral set.
-/

namespace BinomialPowerSums.CompanionJets.Label

open Spectra LucasRelations
noncomputable section

def spectralTag : Label → Bool × ℕ
  | .ordinary s => (false,s+3)
  | .alternating s => (true,s+3)

theorem spectralTag_injective : Function.Injective spectralTag := by
  intro a b
  cases a <;> cases b <;> simp [spectralTag]

theorem spectralTag_exponent (f : Label) : f.spectralTag.2 = f.exponent := by cases f <;> rfl

theorem spectralTag_ge (f : Label) : 3 ≤ f.spectralTag.2 := by
  cases f <;> simp [spectralTag]

def spectralTop (f : Label) : ℝ := leadingValue f.spectralTag

theorem spectralTop_pos (f : Label) : 0 < f.spectralTop := by
  cases f with
  | ordinary s => simp [spectralTop,spectralTag,leadingValue,ordinaryValue,angle]
  | alternating s => exact alternatingValue_pos (s+3) ⟨0,by omega⟩

theorem spectralTop_injective : Function.Injective spectralTop :=
  fun i j h => spectralTag_injective (leadingValue_injOn i.spectralTag_ge j.spectralTag_ge h)

theorem seedRadius_eq (f : Label) : seedRadius f = f.spectralTop⁻¹ := by cases f <;> rfl

theorem inside_larger {f g : Label} (hg : f.spectralTop < g.spectralTop) :
    ‖(g.spectralTop:ℂ)⁻¹‖ * f.spectralTop < 1 := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos g.spectralTop_pos,
    inv_mul_lt_iff₀ g.spectralTop_pos,mul_one]
  exact hg

theorem spectralPoint_ne_zero (f : Label) : (f.spectralTop:ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr f.spectralTop_pos.ne')

end
end BinomialPowerSums.CompanionJets.Label

namespace BinomialPowerSums.PascalRows

open Polynomial Finset Filter Moment Spectra ComplexSeed CompanionJets
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {u : ℕ → ℂ}

def RegularEquation (u : ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ (d : ℕ) (P : Fin (d+1) → ℂ[X]),
    (∑ j, (P j : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[j.val] (PowerSeries.mk u)) = 0 ∧
    (P (Fin.last d)).eval z ≠ 0

theorem regular_of_spectrum (v : Fin m → ℂ)
    (hm : HasPolynomialRecurrence u m)
    (hs : ∀ p : Fin (m+1) → ℂ[X], (∃ i, p i ≠ 0) →
      (∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ) * u (n+i.val) = 0) →
      ∃ c : ℂ, c ≠ 0 ∧ leadingColumn p (OreSymbol.maxDegree p) =
        C c * ∏ k, (X - C (v k))) (z : ℂ) (hz : z ≠ 0)
    (hreg : ∀ i, v i * z ≠ 1) :
    RegularEquation u z := by
  obtain ⟨q,hq,_,N,hN⟩ := hm
  let p (i : Fin (m+1)) := q i.val
  have h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℂ) * u (n+i.val) = 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [← Fin.sum_univ_eq_sum_range] using hN n hn
  obtain ⟨c,hc,hcol⟩ := hs p ⟨0,hq⟩ h
  obtain ⟨d,P,hP,hL⟩ := leading_equation u p (OreSymbol.degree_le_max p) h
  rw [reciprocal_to_product p v c hcol] at hL
  refine ⟨d+1,P,hP,?_⟩
  rw [hL]
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_pow,eval_X]
  refine mul_ne_zero (mul_ne_zero hc <| prod_ne_zero_iff.mpr fun j _ => ?_) (pow_ne_zero _ hz)
  exact sub_ne_zero.mpr (hreg j).symm

theorem regular_ordinary (r : ℕ) (hr : 2 ≤ r) (z : ℂ) (hz : z ≠ 0)
    (hreg : ∀ i : Fin ((r+1)/2), (ordinaryValue r i : ℂ) * z ≠ 1) :
    RegularEquation (ordinarySeries r) z :=
  regular_of_spectrum (u:=ordinarySeries r) (fun j : Fin ((r+1)/2) => (ordinaryValue r j : ℂ))
    (ordinary_least_order r (by omega)).1 (ordinary_minimal_characteristic (by omega)) z hz hreg

theorem regular_alternating (r : ℕ) (hr : 2 ≤ r) (z : ℂ) (hz : z ≠ 0)
    (hreg : ∀ i : Fin (r/2), (alternatingValue r i : ℂ) * z ≠ 1) :
    RegularEquation (alternatingSeries r) z :=
  regular_of_spectrum (u:=alternatingSeries r) (fun j : Fin (r/2) => (alternatingValue r j : ℂ))
    (alternating_least_order hr).1 (alternating_minimal_characteristic hr) z hz hreg

private theorem avoids (z : ℂ) (v M : ℝ) (hin : ‖z‖ * M < 1)
    (hle : |v| ≤ M) : (v:ℂ) * z ≠ 1 := by
  intro he
  have h := congrArg norm he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_comm] at h
  exact ((mul_le_mul_of_nonneg_left hle (norm_nonneg z)).trans_lt hin).ne h

theorem regular_in_disk (f : Label) (z : ℂ) (hz : z ≠ 0)
    (hin : ‖z‖ * f.spectralTop < 1) : RegularEquation f.source z := by
  cases f with
  | ordinary s =>
    apply regular_ordinary (s+3) (by omega) z hz
    intro i
    refine avoids z _ _ hin ?_
    have hl := (ordinary_abs_strictAnti (s+3)).antitone
      (show (⟨0,by omega⟩ : Fin ((s+3+1)/2)) ≤ i from Nat.zero_le _)
    have hp : 0 < ordinaryValue (s+3) 0 := by simp [ordinaryValue,angle]
    exact hl.trans_eq (abs_of_pos hp)
  | alternating s =>
    apply regular_alternating (s+3) (by omega) z hz
    intro i
    refine avoids z _ _ hin ?_
    rw [abs_of_pos (alternatingValue_pos _ i)]
    change alternatingValue (s+3) i.val ≤ alternatingValue (s+3) 0
    refine (alternating_strictAnti (s+3)).antitone (a:=⟨0,by omega⟩) (b:=i) ?_
    exact Nat.zero_le _

end
end BinomialPowerSums.PascalRows
