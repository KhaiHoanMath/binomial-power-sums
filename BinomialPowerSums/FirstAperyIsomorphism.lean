import BinomialPowerSums.FirstApery
import BinomialPowerSums.PiSquare
import BinomialPowerSums.CompanionSolutionSpaces
import BinomialPowerSums.RationalCompanionBasis

/-! # The first two ordinary companion limits as a rational linear isomorphism

For exponents three and four these two companions exhaust the rational
solution space of an ordinary recurrence of order two. Evaluation of the
limit identifies the solution germs with the rational span of one and π².
-/

namespace BinomialPowerSums.AperySpace

open Finset Filter Topology Companions CommonBasis CompanionSolutionSpaces CompanionBasis

noncomputable section

/-- The germ with rational coordinates in the first two ordinary companions. -/
def pairGerm (s : ℕ) : (ℚ × ℚ) →ₗ[ℚ] Germ (atTop : Filter ℕ) ℚ where
  toFun c := Germ.ofFun (fun n => c.1*(ordinary (s+1) n : ℚ) + c.2*ordinaryCompanion (s+1) 1 n)
  map_add' a b := by
    apply Germ.coe_eq.mpr
    filter_upwards with n
    change (a.1+b.1)*_ + (a.2+b.2)*_ = (_+_) + (_+_)
    ring
  map_smul' t a := by
    apply Germ.coe_eq.mpr
    filter_upwards with n
    change (t*a.1)*_ + (t*a.2)*_ = t*(_+_)
    ring

/-- The corresponding linear map sending coordinates to their Apéry value. -/
def pairValue (s : ℕ) : (ℚ × ℚ) →ₗ[ℚ] ℝ where
  toFun c := (c.1:ℝ) + ((c.2*(s+1)/6:ℚ):ℝ)*Real.pi^2
  map_add' a b := by simp [add_mul, add_div]; ring
  map_smul' t a := by simp [Algebra.smul_def]; ring

theorem pairValue_irrational_iff (s : ℕ) (c : ℚ × ℚ) : Irrational (pairValue s c) ↔ c.2 ≠ 0 := by
  change Irrational ((c.1:ℝ) + ((c.2*((s:ℚ)+1)/6:ℚ):ℝ)*Real.pi^2) ↔ _
  rw [irrational_ratCast_add_iff, irrational_ratCast_mul_iff]
  simp [Cartwright.irrational_pi_sq, show (s:ℚ)+1 ≠ 0 by positivity]

theorem pairValue_injective (s : ℕ) : Function.Injective (pairValue s) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  have h : pairValue s c = 0 := hc
  have hz : c.2 = 0 := by
    by_contra hn
    have he := (pairValue_irrational_iff s c).mpr hn
    rw [h] at he
    simp at he
  have hc₁ : c.1 = 0 := by simpa [pairValue, hz] using h
  exact Prod.ext hc₁ hz

theorem limit_of_pairGerm (s : ℕ) {u : ℕ → ℚ} {c : ℚ×ℚ}
    (h : (u : Germ (atTop : Filter ℕ) ℚ) = pairGerm s c) :
    Tendsto (fun n => (u n : ℝ)/(ordinary (s+1) n : ℝ)) atTop (𝓝 (pairValue s c)) := by
  have hv : pairValue s c = (c.1:ℝ) + (c.2:ℝ) * (((s+1:ℕ):ℝ)*Real.pi^2/6) := by
    simp [pairValue]
    ring
  rw [hv]
  apply (tendsto_const_nhds.add ((ordinary_first_apery_limit s).const_mul (c.2:ℝ))).congr'
  filter_upwards [Germ.coe_eq.mp h] with n hn
  change u n = c.1*(ordinary (s+1) n : ℚ) + c.2*ordinaryCompanion (s+1) 1 n at hn
  rw [hn]; push_cast
  field_simp [show (ordinary (s+1) n : ℝ) ≠ 0 by exact_mod_cast (ordinary_pos _ _).ne']

private theorem pairGerm_injective (s : ℕ) : Function.Injective (pairGerm s) := by
  intro a b h
  let u (n : ℕ) := a.1*(ordinary (s+1) n : ℚ) + a.2*ordinaryCompanion (s+1) 1 n
  have hu : (u : Germ (atTop : Filter ℕ) ℚ) = pairGerm s a := rfl
  exact pairValue_injective s (tendsto_nhds_unique (limit_of_pairGerm s hu) (limit_of_pairGerm s (hu.trans h)))

/-- The limit map on the two-companion space as a rational linear isomorphism. -/
def firstTwoAperyEquiv (s : ℕ) : (pairGerm s).range ≃ₗ[ℚ] (pairValue s).range :=
  (LinearEquiv.ofInjective _ (pairGerm_injective s)).symm.trans
    (LinearEquiv.ofInjective _ (pairValue_injective s))

/-- Its range is precisely the set of values of rational polynomials of degree
at most one evaluated at π². -/
theorem mem_pairValue_range (s : ℕ) (x : ℝ) :
    x ∈ (pairValue s).range ↔ ∃ a b : ℚ, x = (a:ℝ) + (b:ℝ)*Real.pi^2 := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c.1,c.2*(s+1)/6,rfl⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨(a,6*b/(s+1)),?_⟩
    change (a:ℝ) + (((6*b/(s+1))*(s+1)/6 : ℚ):ℝ)*_ = _
    field_simp [show (s:ℚ)+1 ≠ 0 by positivity]

/-- Whenever the admissible range has size two (the cubic and quartic rows),
the two-germ domain is the entire rational solution space of a single
width-two recurrence. -/
theorem full_pair_space (s : ℕ) (hs : ((s+1)+1)/2 = 2) :
    ∃ P : Fin 3 → Polynomial ℚ, (∃ i, P i ≠ 0) ∧ ∀ u : ℕ → ℚ,
      SolvesBackward P u ↔ (u : Germ (atTop : Filter ℕ) ℚ) ∈ (pairGerm s).range := by
  have hh := ordinary_common_basis s
  rw [hs] at hh
  obtain ⟨P,hP,hcols,hspace⟩ := hh
  refine ⟨P,hP,fun u => ⟨?_,?_⟩⟩
  · intro hu
    obtain ⟨c,hc,_⟩ := rational_coordinates _ u (ordinaryCompanion_linearIndependent s 2)
      (hspace _ (solves_cast hu))
    refine ⟨(c 0,c 1),Germ.coe_eq.mpr ?_⟩
    filter_upwards [hc] with n hn
    simpa [Fin.sum_univ_two,pairGerm] using hn.symm
  · rintro ⟨c,hc⟩
    have he := Germ.coe_eq.mp hc
    obtain ⟨M,hM⟩ := eventually_atTop.mp he
    filter_upwards [hcols 0,hcols 1,eventually_ge_atTop (M+2)] with n h₀ h₁ hn
    have hu (i : Fin 3) : u (n-i.val) = c.1*ordinaryCompanion (s+1) 0 (n-i.val) +
        c.2*ordinaryCompanion (s+1) 1 (n-i.val) := by
      simpa [pairGerm] using (hM (n-i.val) (by have := i.isLt; omega)).symm
    calc
      ∑ i, (P i).eval (n:ℚ)*u (n-i.val) =
          c.1*(∑ i, (P i).eval (n:ℚ)*ordinaryCompanion (s+1) (0:Fin 2).val (n-i.val)) +
          c.2*(∑ i, (P i).eval (n:ℚ)*ordinaryCompanion (s+1) (1:Fin 2).val (n-i.val)) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [hu]
        norm_num only [Fin.val_zero, Fin.val_one]
        ring
      _ = 0 := by rw [h₀,h₁]; ring

end

end BinomialPowerSums.AperySpace
