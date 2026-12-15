import BinomialPowerSums.SeedConifoldSimple

/-!
# Testing local solutions by a single scalar equation

At the least order the rational relation space is a line. Thus one
annihilator with nonzero leading coefficient is enough to check the
branched solution in the rank-one criterion, including after changing
the embedding of the rational parameter.
-/

namespace BinomialPowerSums.SeedGalois

open ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {u : ℕ → ℂ}

theorem minimal_relation_line (hm : Least u n) (P : Fin (n+1) → K)
    (hp : P (Fin.last n) ≠ 0) (hu : ∑ i, P i • jet u i.val = 0)
    (Q : Fin (n+1) → K) (hq : ∑ i, Q i • jet u i.val = 0) :
    ∃ c : K, ∀ i, Q i = c * P i := by
  let c := Q (Fin.last n) / P (Fin.last n)
  let R (i : Fin (n+1)) := Q i - c * P i
  have hl : R (Fin.last n) = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hp).symm
  have hr : ∑ i, R i • jet u i.val = 0 := by
    simp only [Algebra.smul_def] at hu hq
    simp only [R,Algebra.smul_def,map_sub,map_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hu,hq,mul_zero,sub_zero]
  rw [Fin.sum_univ_castSucc,hl,Algebra.smul_def (0 : K),map_zero,zero_mul,add_zero] at hr
  have he (i) : R i = 0 := Fin.lastCases hl
    (Fintype.linearIndependent_iff.mp (independent hm) (fun j => R j.castSucc) hr) i
  exact ⟨c,fun i => sub_eq_zero.mp (he i)⟩

variable {F : Type} [Field F] [Algebra K F] [Differential F]

theorem localSolution_iff (hm : Least u n) (P : Fin (n+1) → K)
    (hp : P (Fin.last n) ≠ 0) (hu : ∑ i, P i • jet u i.val = 0) (x : F) :
    LocalSolution u n x ↔
      ∑ i, algebraMap K F (P i) * Differential.deriv^[i.val] x = 0 := by
  refine ⟨fun h => h P hu,fun h Q hq => ?_⟩
  obtain ⟨c,hc⟩ := minimal_relation_line hm P hp hu Q hq
  simp only [hc,map_mul,mul_assoc,← Finset.mul_sum,h,mul_zero]

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E] [Algebra ℂ F]
  [IsScalarTower ℂ K F] [DifferentialAlgebra K F] {d : ℕ}

/-- Two scalar equations suffice. Only the moved solution needs to
solve the minimal equation. The fixed family can be constructed from
an annihilator of higher order. -/
theorem Frame.simple_variation_equation (C : Frame n E) (hm : Least u n)
    (hC : C.D = connection hm) (hn : 0 < n)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (σ : automorphisms F) (x : F) (hx : σ.val x ≠ x)
    (P : Fin (n+1) → K) (hp : P (Fin.last n) ≠ 0) (hu : ∑ i, P i • jet u i.val = 0)
    (hs : ∑ i, algebraMap K F (P i) * Differential.deriv^[i.val] x = 0)
    (y : Fin d → F) (hi : LinearIndependent ℂ y) (hy : ∀ i, σ.val (y i) = y i)
    (R : Fin (d+2) → K) (hr : R (Fin.last (d+1)) ≠ 0)
    (hu' : ∑ i, R i • jet u i.val = 0)
    (he : ∀ i, ∑ j, algebraMap K F (R j) * Differential.deriv^[j.val] (y i) = 0) :
    RankOneVariation C.image :=
  C.simple_variation u hm hC hn hc σ x hx ((localSolution_iff hm P hp hu x).mpr hs)
    y hi hy R hr hu' he

end
end BinomialPowerSums.SeedGalois
