import BinomialPowerSums.AllApery
import BinomialPowerSums.RationalCompanionBasis
import BinomialPowerSums.CompanionSolutionSpaces
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Localization.Integral
import BinomialPowerSums.DifferentialEquation

/-! # The ordinary Apéry limit map and its period space -/

namespace BinomialPowerSums.AperySpace

open Finset Filter
open scoped Topology

noncomputable section

open Companions AperyConstants

/-- A vector of rational companion coordinates as a rational sequence germ. -/
def companionGerm (s q : ℕ) : (Fin q → ℚ) →ₗ[ℚ] Germ (atTop : Filter ℕ) ℚ where
  toFun c := Germ.ofFun (fun n => ∑ j, c j * ordinaryCompanion (s+1) j.val n)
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

/-- The rational span of the first `q` even powers of π. -/
def periodSpace (q : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range (fun j : Fin q => Real.pi^(2*j.val)))

/-- The limit value of a rational combination in its companion coordinates. -/
def companionValue (s q : ℕ) : (Fin q → ℚ) →ₗ[ℚ] ℝ :=
  Fintype.linearCombination ℚ (fun j : Fin q => (phi (s+1) j.val:ℝ)*Real.pi^(2*j.val))

theorem companionValue_apply (s q : ℕ) (c : Fin q → ℚ) :
    companionValue s q c = ∑ j, (c j:ℝ)*((phi (s+1) j.val:ℝ)*Real.pi^(2*j.val)) := by
  simp [companionValue,Fintype.linearCombination_apply,Algebra.smul_def]

theorem ratio_of_companionGerm (s q : ℕ) (c : Fin q → ℚ) (u : ℕ → ℚ)
    (h : (u : Germ (atTop : Filter ℕ) ℚ) = companionGerm s q c) :
    Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop (𝓝 (companionValue s q c)) := by
  rw [companionValue_apply]
  exact ordinary_combination_apery_limit s q c u (Germ.coe_eq.mp h)

/-- Every rational linear combination of the even powers of π in the
admissible range is attained, since every even inverse-sinc coefficient
is positive. -/
theorem companionValue_range (s q : ℕ) : (companionValue s q).range = periodSpace q := by
  ext x
  rw [periodSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨fun j => c j * phi (s+1) j.val, ?_⟩
    rw [companionValue_apply]
    simp [Algebra.smul_def,mul_assoc]
  · rintro ⟨a,ha⟩
    refine ⟨fun j => a j/phi (s+1) j.val, ?_⟩
    rw [←ha,companionValue_apply]
    apply sum_congr rfl
    intro j _
    have hn : (phi (s+1) j.val:ℝ) ≠ 0 := by exact_mod_cast (phi_pos s j.val).ne'
    simp only [Algebra.smul_def,Rat.cast_div]
    rw [←mul_assoc,div_mul_cancel₀ _ hn]
    rfl

/-- Transcendence of π makes every finite set of its even powers linearly
independent over the rationals. -/
theorem evenPowers_linearIndependent (hpi : Transcendental ℤ Real.pi) (q : ℕ) :
    LinearIndependent ℚ (fun j : Fin q => Real.pi^(2*j.val)) := by
  let E := (Polynomial.aeval Real.pi : Polynomial ℚ →ₐ[ℚ] ℝ)
  have hinj : Function.Injective E := transcendental_iff_injective.mp (fun h => hpi ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h))
  have hb := (Polynomial.basisMonomials ℚ).linearIndependent.map' E.toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  have hmap : Function.Injective (fun j : Fin q => 2*j.val) := by
    intro i j hij
    apply Fin.ext
    change 2*i.val=2*j.val at hij
    omega
  simpa [E,Polynomial.coe_basisMonomials,Polynomial.aeval_monomial,Function.comp_def]
    using hb.comp (fun j : Fin q => 2*j.val) hmap

theorem companionValue_injective (hpi : Transcendental ℤ Real.pi) (s q : ℕ) :
    Function.Injective (companionValue s q) := by
  intro a b hab
  have e : ∑ j : Fin q, (a j*phi (s+1) j.val) • Real.pi^(2*j.val) =
      ∑ j : Fin q, (b j*phi (s+1) j.val) • Real.pi^(2*j.val) := by
    change (∑ j, ((a j*phi (s+1) j.val:ℚ):ℝ) * _) =
      ∑ j, ((b j*phi (s+1) j.val:ℚ):ℝ) * _
    simpa only [companionValue_apply,Rat.cast_mul,mul_assoc] using hab
  funext j
  exact mul_right_cancel₀ (phi_pos s j.val).ne'
    ((Fintype.linearIndependent_iffₛ.mp (evenPowers_linearIndependent hpi q)) _ _ e j)

private theorem companionGerm_injective (hpi : Transcendental ℤ Real.pi) (s q : ℕ) :
    Function.Injective (companionGerm s q) := by
  intro a b h
  let u (n : ℕ) := ∑ j, a j * ordinaryCompanion (s+1) j.val n
  have ha : (u : Germ (atTop : Filter ℕ) ℚ) = companionGerm s q a := rfl
  exact companionValue_injective hpi s q (tendsto_nhds_unique (ratio_of_companionGerm s q a u ha)
    (ratio_of_companionGerm s q b u (ha.trans h)))

/-- The Apéry ratio limit identifies the rational companion space with the
first `q` even powers of π. -/
def ordinaryAperyEquiv (hpi : Transcendental ℤ Real.pi) (s q : ℕ) :
    (companionGerm s q).range ≃ₗ[ℚ] periodSpace q :=
  (LinearEquiv.ofInjective _ (companionGerm_injective hpi s q)).symm.trans
    ((LinearEquiv.ofInjective _ (companionValue_injective hpi s q)).trans
      (LinearEquiv.ofEq _ _ (companionValue_range s q)))

/-- The image under the isomorphism is the actual limit of every rational
representative of the input germ. -/
theorem ordinaryAperyEquiv_tendsto (hpi : Transcendental ℤ Real.pi) (s q : ℕ)
    (u : ℕ → ℚ) (hu : (u : Germ (atTop : Filter ℕ) ℚ) ∈ (companionGerm s q).range) :
    Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
      (𝓝 ((ordinaryAperyEquiv hpi s q ⟨u,hu⟩ : periodSpace q):ℝ)) := by
  obtain ⟨c,hc⟩ := hu
  have h := ratio_of_companionGerm s q c u hc.symm
  convert h using 2
  dsimp [ordinaryAperyEquiv]
  congr 1
  apply companionGerm_injective hpi s q
  exact (congrArg Subtype.val ((LinearEquiv.ofInjective _ (companionGerm_injective hpi s q)).apply_symm_apply
    ⟨(u : Germ (atTop : Filter ℕ) ℚ),⟨c,hc⟩⟩)).trans hc.symm

/-- In the manuscript's ordinary recurrence range, the companion domain of
the limit map is the entire rational solution space of one common recurrence. -/
theorem full_ordinary_companion_space (s : ℕ) :
    ∃ P : Fin (((s+1)+1)/2+1) → Polynomial ℚ, (∃ i, P i ≠ 0) ∧ ∀ u : ℕ → ℚ,
      CommonBasis.SolvesBackward P u ↔
        (u : Germ (atTop : Filter ℕ) ℚ) ∈ (companionGerm s (((s+1)+1)/2)).range := by
  obtain ⟨P,hP,hcol,hs⟩ := CompanionSolutionSpaces.ordinary_common_basis s
  refine ⟨P,hP,fun u => ⟨fun hu => ?_,fun hu => ?_⟩⟩
  · obtain ⟨c,hc,_⟩ := CompanionBasis.rational_coordinates _ u (ordinaryCompanion_linearIndependent s _)
      (hs _ (CompanionSolutionSpaces.solves_cast hu))
    exact ⟨c,Germ.coe_eq.mpr (hc.mono fun _ h => h.symm)⟩
  · obtain ⟨c,hc⟩ := hu
    exact DifferentialEquation.solves_combination P _ hcol c u (Germ.coe_eq.mp hc.symm)

end
end BinomialPowerSums.AperySpace
