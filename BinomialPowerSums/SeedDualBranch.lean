import BinomialPowerSums.SeedDualFrobenius
import BinomialPowerSums.SeedDualVariation

/-! # A rank-one element from a simple nonresonant point of a minimal operator -/

namespace BinomialPowerSums.SeedDual

open PeriodSubquotient ComplexSeed SeedGalois
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {n d : ℕ} {E F : Type} [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra ℂ E] [Algebra ℂ F] [Differential E] [Differential F] [IsScalarTower ℂ K E]
  [IsScalarTower ℂ K F] [DifferentialAlgebra K E] [DifferentialAlgebra K F]

private theorem proportional {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (y : Fin (n+1) → V) (hy : LinearIndependent k (fun i : Fin n => y i.castSucc))
    (R S : Fin (n+1) → k) (hr : R (Fin.last n) ≠ 0)
    (hu : ∑ i, R i • y i = 0) (hs : ∑ i, S i • y i = 0) :
    ∃ a : k, ∀ i, S i = a * R i := by
  let a := S (Fin.last n) / R (Fin.last n)
  have hz : S (Fin.last n) - a * R (Fin.last n) = 0 := by
    rw [show a = S (Fin.last n) / R (Fin.last n) from rfl,div_mul_cancel₀ _ hr,sub_self]
  have ht : ∑ j, (S j - a * R j) • y j = 0 := by
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hs,hu,
      smul_zero,sub_zero]
  rw [Fin.sum_univ_castSucc,hz,zero_smul,add_zero] at ht
  have hi := Fintype.linearIndependent_iff.mp hy
    (fun i => S i.castSucc - a * R i.castSucc) ht
  refine ⟨a,fun i => ?_⟩
  refine Fin.lastCases (sub_eq_zero.mp hz) ?_ i
  intro j
  exact sub_eq_zero.mp (hi j)

omit [Algebra ℂ F] [IsScalarTower ℂ K F] [DifferentialAlgebra K F] in
theorem minimal_local (u : ℕ → ℂ) (hm : Least u n)
    (R : Fin (n+1) → K) (hr : R (Fin.last n) ≠ 0) (hu : ∑ i, R i • jet u i.val = 0)
    (x : F) (he : ∑ j, algebraMap K F (R j) * Differential.deriv^[j.val] x = 0) :
    LocalSolution u n x := by
  intro S hs
  obtain ⟨a,eq⟩ := proportional (fun j => jet u j.val) (independent hm) R S hr hu hs
  simp_rw [eq,map_mul,mul_assoc]
  rw [← Finset.mul_sum,he,mul_zero]

theorem nonresonant_variation (B : Frame (d+1) E) (u : ℕ → ℂ) (hm : Least u (d+1))
    (hB : B.D = connection hm)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (σ : automorphisms F)
    (ι : ℂ⟦X⟧ →ₐ[ℂ] F) (hι : ∀ p : ℂ⟦X⟧, ι (PowerSeries.derivative ℂ p) = (ι p)′)
    (hfix : ∀ p, σ.val (ι p) = ι p)
    (P : Fin (d+2) → ℂ⟦X⟧)
    (h0 : PowerSeries.constantCoeff (P (Fin.last (d+1))) = 0)
    (h1 : PowerSeries.coeff 1 (P (Fin.last (d+1))) ≠ 0)
    (α : ℂ) (hα : ∀ k : ℤ, α ≠ k)
    (hi : PowerSeries.coeff 0 (P (Fin.last d).castSucc) +
      PowerSeries.coeff 1 (P (Fin.last (d+1))) * (α - d) = 0)
    (z : F) (hz : ι PowerSeries.X * z′ = algebraMap ℂ F α * z) (hmove : σ.val z ≠ z)
    (R : Fin (d+2) → K) (hR : ∀ j, ι (P j) = algebraMap K F (R j))
    (hu : ∑ i,R i • jet u i.val = 0) :
    RankOneVariation B.image := by
  obtain ⟨y,hy,he⟩ := frobenius ι hι P h0 h1 α hα hi z hz
  have hne : ι y ≠ 0 := by
    apply (map_ne_zero_iff _ (injective_taylor ι hι)).mpr
    intro h
    rw [h,map_zero] at hy
    exact zero_ne_one hy
  have hr : R (Fin.last (d+1)) ≠ 0 := by
    intro h
    have hp := hR (Fin.last (d+1))
    rw [h,map_zero,← map_zero ι] at hp
    exact h1 (by rw [injective_taylor ι hι hp,map_zero])
  refine simple_variation B u hm hB (Nat.succ_pos _) hc σ (z * ι y)
    ?_ (minimal_local u hm R hr hu _ ?_) ι hι hfix P h0 h1 R hR hu
  · rw [map_mul,hfix]
    exact fun h => hmove (mul_right_cancel₀ hne h)
  · simpa only [hR] using he

end
end BinomialPowerSums.SeedDual
