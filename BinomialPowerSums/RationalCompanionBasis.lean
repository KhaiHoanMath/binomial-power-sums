import BinomialPowerSums.ArithmeticTransfer
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rational coordinates in a complex companion space

A rational-valued germ in the complex span of independent rational-valued
companions has unique rational coordinates. A rational-linear retraction
of the complex scalars recovers the coordinates without choosing evaluation
indices or an initial-value interval.
-/

namespace BinomialPowerSums.CompanionBasis

open Filter Finset

private theorem rational_retraction :
    ∃ L : ℂ →ₗ[ℚ] ℚ, ∀ q : ℚ, L (q : ℂ) = q := by
  let i := Algebra.linearMap ℚ ℂ
  have hi : Function.Injective i := (algebraMap ℚ ℂ).injective
  obtain ⟨L,hL⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨L, fun q => LinearMap.congr_fun hL q⟩

private theorem germ_combo {q : ℕ} (c : Fin q → ℂ) (u : Fin q → ℕ → ℚ) :
    ∑ i, c i • ((fun n => (u i n:ℂ)) : Germ (atTop : Filter ℕ) ℂ) =
    Germ.ofFun (fun n => ∑ i, c i * (u i n : ℂ)) := by
  change ∑ i, (Germ.coeAddHom (atTop : Filter ℕ)) (c i • (fun n => (u i n:ℂ))) = _
  rw [← map_sum]
  apply congrArg (fun f : ℕ → ℂ => (Germ.ofFun f : Germ atTop ℂ))
  ext n
  simp [smul_eq_mul]

/-- Unique rational coordinates of a rational-valued sequence germ in the
complex span of independent rational-valued germs. -/
theorem rational_coordinates {q : ℕ} (u : Fin q → ℕ → ℚ) (v : ℕ → ℚ)
    (hi : LinearIndependent ℂ (fun j =>
      ((fun n => (u j n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)))
    (hs : ((fun n => (v n : ℂ)) : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ
      (Set.range (fun j => ((fun n => (u j n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)))) :
    ∃! c : Fin q → ℚ, ∀ᶠ n in atTop, v n = ∑ j, c j * u j n := by
  classical
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
  obtain ⟨L,hL⟩ := rational_retraction
  have he := Germ.coe_eq.mp ((germ_combo a u).symm.trans ha)
  have hcoord : ∀ᶠ n in atTop, v n = ∑ j, L (a j) * u j n := by
    filter_upwards [he] with n hn
    change ∑ j, a j * (u j n : ℂ) = (v n : ℂ) at hn
    rw [← hL (v n), ← hn, map_sum]
    apply sum_congr rfl
    intro j _
    calc
      L (a j * (u j n : ℂ)) = L ((u j n) • a j) := by rw [Algebra.smul_def, mul_comm]; rfl
      _ = u j n * L (a j) := L.map_smul _ _
      _ = L (a j) * u j n := mul_comm _ _
  refine ⟨fun j => L (a j), hcoord, ?_⟩
  intro c hc
  have heq : ∀ᶠ n in atTop, ∑ j, (((c j - L (a j) : ℚ) : ℂ) * (u j n : ℂ)) = 0 := by
    filter_upwards [hc,hcoord] with n hc' hL'
    have hz : ∑ j, (c j - L (a j)) * u j n = 0 := by
      simp only [sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr (hc'.symm.trans hL')
    exact_mod_cast hz
  have hz := (ArithmeticTransfer.germ_sum_eq_zero_iff (fun j n => (u j n : ℂ))
    (fun j => ((c j - L (a j) : ℚ) : ℂ))).2 heq
  funext j
  have hj := Fintype.linearIndependent_iff.1 hi _ hz j
  have hj' : c j - L (a j) = 0 := by exact_mod_cast hj
  exact sub_eq_zero.mp hj'

end BinomialPowerSums.CompanionBasis
