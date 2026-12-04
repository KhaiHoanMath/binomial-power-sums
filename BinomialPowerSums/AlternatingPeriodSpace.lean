import BinomialPowerSums.CanonicalAperySpace
import BinomialPowerSums.AlternatingApery
import BinomialPowerSums.PositiveConstants

/-! # The alternating Apéry limit and its rational period space -/

namespace BinomialPowerSums.AperySpace

open Finset Filter
open scoped Topology

noncomputable section

open Companions AperyConstants

/-- A vector of rational companion coordinates as a rational sequence germ. -/
def alternatingGerm (s q : ℕ) : (Fin q → ℚ) →ₗ[ℚ] Germ (atTop : Filter ℕ) ℚ where
  toFun c := Germ.ofFun (fun n => ∑ j, c j * alternatingCompanion (s+2) j.val n)
  map_add' a b := by
    apply Germ.coe_eq.mpr
    filter_upwards with n
    change (∑ j, (a j+b j)*_) = _+_
    simp [add_mul,sum_add_distrib]
  map_smul' t a := by
    apply Germ.coe_eq.mpr
    filter_upwards with n
    change (∑ j, (t*a j)*_) = t*(∑ j, a j*_)
    simp [mul_sum,mul_assoc]

/-- The limit value of a rational combination in its companion coordinates. -/
def alternatingValue (s q : ℕ) : (Fin q → ℚ) →ₗ[ℚ] ℝ :=
  Fintype.linearCombination ℚ (fun j : Fin q => (beta (s+2) j.val:ℝ)*Real.pi^(2*j.val))

theorem alternatingValue_apply (s q : ℕ) (c : Fin q → ℚ) :
    alternatingValue s q c = ∑ j, (c j:ℝ)*((beta (s+2) j.val:ℝ)*Real.pi^(2*j.val)) := by
  simp [alternatingValue,Fintype.linearCombination_apply,Algebra.smul_def]

theorem ratio_of_alternatingGerm (s q : ℕ) (hq : q ≤ (s+2)/2) (c : Fin q → ℚ) (u : ℕ → ℚ)
    (h : (u : Germ (atTop : Filter ℕ) ℚ) = alternatingGerm s q c) :
    Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop (𝓝 (alternatingValue s q c)) := by
  rw [alternatingValue_apply]
  exact alternating_combination_apery_limit (s+2) q (by omega) (fun j => by have := j.isLt; omega) c u (Germ.coe_eq.mp h)

/-- Every rational linear combination of the even powers of π in the
admissible range is attained, since every cosine-weighted coefficient
in the admissible range is positive. -/
theorem alternatingValue_range (s q : ℕ) (hq : q ≤ (s+2)/2) : (alternatingValue s q).range = periodSpace q := by
  ext x
  rw [periodSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨fun j => c j * beta (s+2) j.val, ?_⟩
    rw [alternatingValue_apply]
    simp [Algebra.smul_def,mul_assoc]
  · rintro ⟨a,ha⟩
    refine ⟨fun j => a j/beta (s+2) j.val, ?_⟩
    rw [←ha,alternatingValue_apply]
    apply sum_congr rfl
    intro j _
    have hn : (beta (s+2) j.val:ℝ) ≠ 0 := by exact_mod_cast (beta_pos s j.val (by have := j.isLt; omega)).ne'
    simp only [Algebra.smul_def,Rat.cast_div]
    rw [←mul_assoc,div_mul_cancel₀ _ hn]
    rfl

theorem alternatingValue_injective (s q : ℕ) (hq : q ≤ (s+2)/2) :
    Function.Injective (alternatingValue s q) := by
  intro a b hab
  have e : ∑ j : Fin q, (a j*beta (s+2) j.val) • Real.pi^(2*j.val) =
      ∑ j : Fin q, (b j*beta (s+2) j.val) • Real.pi^(2*j.val) := by
    change (∑ j, ((a j*beta (s+2) j.val:ℚ):ℝ) * _) =
      ∑ j, ((b j*beta (s+2) j.val:ℚ):ℝ) * _
    simpa only [alternatingValue_apply,Rat.cast_mul,mul_assoc] using hab
  funext j
  exact mul_right_cancel₀ (beta_pos s j.val (by have := j.isLt; omega)).ne'
    ((Fintype.linearIndependent_iffₛ.mp (evenPowers_linearIndependent Real.transcendental_pi q)) _ _ e j)

private theorem alternatingGerm_injective (s q : ℕ) (hq : q ≤ (s+2)/2) :
    Function.Injective (alternatingGerm s q) := by
  intro a b h
  let u (n : ℕ) := ∑ j, a j * alternatingCompanion (s+2) j.val n
  have ha : (u : Germ (atTop : Filter ℕ) ℚ) = alternatingGerm s q a := rfl
  exact alternatingValue_injective s q hq (tendsto_nhds_unique (ratio_of_alternatingGerm s q hq a u ha)
    (ratio_of_alternatingGerm s q hq b u (ha.trans h)))

/-- The Apéry ratio limit identifies the rational companion space with the
first `q` even powers of π. -/
def alternatingLimitEquiv (s q : ℕ) (hq : q ≤ (s+2)/2) :
    (alternatingGerm s q).range ≃ₗ[ℚ] periodSpace q :=
  (LinearEquiv.ofInjective _ (alternatingGerm_injective s q hq)).symm.trans
    ((LinearEquiv.ofInjective _ (alternatingValue_injective s q hq)).trans
      (LinearEquiv.ofEq _ _ (alternatingValue_range s q hq)))

/-- The image under the isomorphism is the actual limit of every rational
representative of the input germ. -/
theorem alternatingLimitEquiv_tendsto (s q : ℕ) (hq : q ≤ (s+2)/2)
    (u : ℕ → ℚ) (hu : (u : Germ (atTop : Filter ℕ) ℚ) ∈ (alternatingGerm s q).range) :
    Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop
      (𝓝 ((alternatingLimitEquiv s q hq ⟨u,hu⟩ : periodSpace q):ℝ)) := by
  obtain ⟨c,hc⟩ := hu
  have h := ratio_of_alternatingGerm s q hq c u hc.symm
  convert h using 2
  dsimp [alternatingLimitEquiv]
  congr 1
  apply alternatingGerm_injective s q hq
  exact (congrArg Subtype.val ((LinearEquiv.ofInjective _ (alternatingGerm_injective s q hq)).apply_symm_apply
    ⟨(u : Germ (atTop : Filter ℕ) ℚ),⟨c,hc⟩⟩)).trans hc.symm

/-- In the manuscript's alternating recurrence range, the companion domain of
the limit map is the entire rational solution space of one common recurrence. -/
theorem full_alternating_companion_space (s : ℕ) :
    ∃ P : Fin ((s+2)/2+1) → Polynomial ℚ, (∃ i, P i ≠ 0) ∧ ∀ u : ℕ → ℚ,
      CommonBasis.SolvesBackward P u ↔
        (u : Germ (atTop : Filter ℕ) ℚ) ∈ (alternatingGerm s ((s+2)/2)).range := by
  obtain ⟨P,hP,hcol,hs⟩ := CompanionSolutionSpaces.alternating_common_basis (s+1)
  refine ⟨P,hP,fun u => ⟨fun hu => ?_,fun hu => ?_⟩⟩
  · obtain ⟨c,hc,_⟩ := CompanionBasis.rational_coordinates _ u (alternatingCompanion_linearIndependent (s+1))
      (hs _ (CompanionSolutionSpaces.solves_cast hu))
    exact ⟨c,Germ.coe_eq.mpr (hc.mono fun _ h => h.symm)⟩
  · obtain ⟨c,hc⟩ := hu
    exact DifferentialEquation.solves_combination P _ hcol c u (Germ.coe_eq.mp hc.symm)

end
end BinomialPowerSums.AperySpace
