import BinomialPowerSums.SeedMixtureOddRadial
import BinomialPowerSums.PrimeJetSix
import BinomialPowerSums.HigherJetFields

/-!
# Transport from the separating disk to differential fields

Dilation by 28/2^r moves the positive singularity of the r-th
ordinary seed to 1/28. All derivatives of lower ordinary seeds then
converge beyond 1/24. For r ≥ 5 the same holds for the Dixon seed,
since 27·28 < 24·32.
-/

namespace BinomialPowerSums.SeedMixture.OddSeeds

open PrimeJet CompanionJets LucasRelations PowerSeries
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance] PrimeJet.analyticAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

def outer (r : ℕ) : Set Label :=
  {f | ∃ B : ℝ, 0 < B ∧ B * ‖scale r‖ < 24 ∧
    ∀ n, ‖(f.companion f.seedIndex n : ℂ)‖ ≤ B^n}

private theorem scale_norm (r : ℕ) : ‖scale r‖ = (28:ℝ) / 2^r := by
  norm_num [scale,norm_div]

theorem ordinary_mem {s r : ℕ} (h : s+3 < r) : Label.ordinary s ∈ outer r := by
  refine ⟨(2:ℝ)^(s+3),by positivity,?_,?_⟩
  · rw [scale_norm,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    rw [pow_succ] at he
    linarith [show (0:ℝ) < 2^(s+3) by positivity]
  · intro n
    simp only [Label.companion,Label.seedIndex,Companions.ordinaryCompanion_zero,
      Rat.cast_natCast,Complex.norm_natCast]
    exact_mod_cast Dixon.ordinary_bound (by omega : 0 < s+3) n

theorem dixon_mem {r : ℕ} (hr : 5 ≤ r) : Label.alternating 0 ∈ outer r := by
  refine ⟨27,by norm_num,?_,?_⟩
  · rw [scale_norm,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr]
  · intro n
    simp only [Label.companion,Label.seedIndex,Companions.alternatingCompanion_zero,
      Rat.cast_intCast,Complex.norm_intCast]
    have hp : 0 < alternating 3 n := TorusSymbol.alternating_pos (by decide) n
    have h : (alternating 3 n:ℝ)/27^n ≤ 1 :=
      (Dixon.dixon_bounds n).2.trans (div_le_one_of_le₀ (by simp) (by positivity))
    rw [abs_of_pos (by exact_mod_cast hp)]
    simpa only [one_mul] using (div_le_iff₀ (by positivity : 0 < (27:ℝ)^n)).mp h

private theorem analytic {r : ℕ} {f : Label} (hf : f ∈ outer r) (d : ℕ) :
    rescale (scale r) ((derivative ℂ)^[d]
      (mk fun n => (f.companion f.seedIndex n : ℂ))) ∈ analyticRing := by
  obtain ⟨B,hB,hle,hb⟩ := hf
  have hn : ‖B * ‖scale r‖ * (24:ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have h := (summable_descFactorial_mul_geometric_of_norm_lt_one d hn).mul_right (B^d)
  apply Summable.of_norm
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  have hr : ‖(diskRadius:ℂ)‖ = (24:ℝ)⁻¹ := by norm_num [diskRadius]
  simp only [coeff_rescale,coeff_iterate_derivative,coeff_mk,norm_mul,norm_pow,
    Complex.norm_natCast,Nat.add_descFactorial_eq_ascFactorial,hr]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb (n+d)) (Nat.cast_nonneg _)) (by positivity))
    (by positivity)) ?_
  rw [pow_add,mul_pow,mul_pow]
  exact le_of_eq (by ring)

private theorem scale_ne (r : ℕ) : scale r ≠ 0 := by
  unfold scale
  norm_num

def dilate (r : ℕ) : L →+* L :=
  IsFractionRing.lift (g := emb.comp (rescale (scale r)))
    (emb_injective.comp (rescale_injective (scale_ne r)))

theorem dilate_emb (r : ℕ) (f : ℂ⟦X⟧) :
    dilate r (emb f) = emb (rescale (scale r) f) :=
  IsFractionRing.lift_algebraMap
    (g := emb.comp (rescale (scale r))) (emb_injective.comp (rescale_injective (scale_ne r))) f

private theorem poly (r : ℕ) (P : Polynomial ℂ) :
    rescale (scale r) (P : ℂ⟦X⟧) ∈ analyticRing := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [Polynomial.coe_add,map_add]
    exact add_mem hp hq
  | monomial n a =>
    have he : rescale (scale r) (C a) = C a := by
      ext i
      cases i <;> simp [coeff_rescale,coeff_C]
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,map_mul,he,map_pow,rescale_X]
    have hC (b : ℂ) : C b ∈ analyticRing := by
      simpa only [Polynomial.coe_C] using polynomial_analytic (Polynomial.C b)
    have hX : X ∈ analyticRing := by
      simpa only [Polynomial.coe_X] using polynomial_analytic (Polynomial.X : Polynomial ℂ)
    exact mul_mem (hC a) (pow_mem (mul_mem (hC _) hX) _)

/-- Transport an analytic obstruction to the differential field of all
seeds whose dilates have a geometric majorant on the separating disk. -/
theorem over_outer_field (r : ℕ) {x : L} (h : Transcendental analyticRing (dilate r x)) :
    Transcendental (seedDifferentialField (outer r)) x := by
  let E := seedDifferentialField (outer r)
  let C := Subalgebra.algebraicClosure analyticRing L
  have he (s : ℂ⟦X⟧) (hs : s ∈ analyticRing) : emb s ∈ C :=
    isAlgebraic_algebraMap (A := L) (⟨s,hs⟩ : analyticRing)
  have hp (P : Polynomial ℂ) :
      dilate r (algebraMap K L (algebraMap (Polynomial ℂ) K P)) ∈ C := by
    change dilate r ((P : K) : L) ∈ C
    rw [← RatFunc.coe_coe]
    exact (dilate_emb r _).symm ▸ he _ (poly r P)
  have hc : ∀ y ∈ E, dilate r y ∈ C := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨f,d⟩,rfl⟩ := hy
      change dilate r (emb _) ∈ C
      rw [dilate_emb]
      exact he _ (analytic f.property d)
    | algebraMap a =>
      induction a using RatFunc.induction_on with
      | f p q _ =>
        rw [map_div₀,map_div₀,div_eq_mul_inv]
        exact C.mul_mem (hp p) (IsAlgebraic.inv (hp q))
    | add x y _ _ hx hy => rw [map_add]; exact C.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact C.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact IsAlgebraic.inv hx
  let e : E →+* C := ((dilate r).comp (algebraMap E L)).codRestrict C
    (fun z => hc _ z.property)
  exact (h.extendScalars C).of_ringHom_of_comp_eq e (dilate r) e.injective rfl

end
end BinomialPowerSums.SeedMixture.OddSeeds
