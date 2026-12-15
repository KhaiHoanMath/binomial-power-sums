import BinomialPowerSums.SeedDualBranch
import BinomialPowerSums.FormalLogTranslations

/-! # Change of local parameter for the nonresonant branch criterion -/

namespace BinomialPowerSums.SeedDual

open PeriodSubquotient ComplexSeed SeedGalois
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open FifthComplex (parameter parameter_polynomial)
open scoped Polynomial

theorem translate_parameter (c : ℂ) (a : K) :
    (FormalLog.translation ℂ c a)′ = FormalLog.translation ℂ c a′ := by
  let τ := FormalLog.translation ℂ c
  have hd (b : ℂ) : (algebraMap ℂ K b)′ = 0 := by
    rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,parameter_polynomial,
      Polynomial.derivative_C,map_zero]
  have hx : (RatFunc.X : K)′ = 1 := by
    rw [← RatFunc.algebraMap_X,parameter_polynomial,Polynomial.derivative_X,map_one]
  have hp (p : Polynomial ℂ) :
      (τ (algebraMap ℂ[X] K p))′ = τ (algebraMap ℂ[X] K p)′ := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n b =>
      rw [show Polynomial.monomial n b = Polynomial.C b * Polynomial.X ^ n from
        (Polynomial.C_mul_X_pow_eq_monomial (a := b) (n := n)).symm]
      simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      rw [show RatFunc.C b = algebraMap ℂ K b from rfl]
      simp only [τ,FormalLog.translation_coefficient,FormalLog.translation_log,
        Derivation.leibniz,Derivation.leibniz_pow,hd,hx,map_one,map_add,map_zero,add_zero,
        smul_eq_mul,map_mul,map_pow,map_nsmul]
  change (τ a)′ = τ a′
  induction a using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,map_sub,map_mul,map_pow,map_inv₀,hp]

theorem local_variation {d : ℕ} {E F : Type} [Field E] [Field F] [Algebra K E]
    [Algebra ℂ E] [Algebra ℂ F] [Differential E] [Differential F]
    [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
    (B : Frame (d+1) E) (u : ℕ → ℂ) (hm : Least u (d+1))
    (hB : B.D = connection hm)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (ρ : K →+* F) (hρ : ∀ a, ρ (algebraMap ℂ K a) = algebraMap ℂ F a)
    (hd : ∀ a, (ρ a)′ = ρ a′)
    (σ : F ≃+* F) (hσ : ∀ a, σ (ρ a) = ρ a) (ht : ∀ a, (σ a)′ = σ a′)
    (ι : ℂ⟦X⟧ →ₐ[ℂ] F) (hι : ∀ p : ℂ⟦X⟧, ι (PowerSeries.derivative ℂ p) = (ι p)′)
    (hfix : ∀ p, σ (ι p) = ι p)
    (P : Fin (d+2) → ℂ⟦X⟧)
    (h0 : PowerSeries.constantCoeff (P (Fin.last (d+1))) = 0)
    (h1 : PowerSeries.coeff 1 (P (Fin.last (d+1))) ≠ 0)
    (α : ℂ) (hα : ∀ k : ℤ, α ≠ k)
    (hi : PowerSeries.coeff 0 (P (Fin.last d).castSucc) +
      PowerSeries.coeff 1 (P (Fin.last (d+1))) * (α - d) = 0)
    (z : F) (hz : ι PowerSeries.X * z′ = algebraMap ℂ F α * z) (hmove : σ z ≠ z)
    (R : Fin (d+2) → K) (hR : ∀ j, ι (P j) = ρ (R j))
    (hu : ∑ i,R i • jet u i.val = 0) :
    RankOneVariation B.image := by
  let _ : Algebra K F := ρ.toAlgebra
  have : IsScalarTower ℂ K F := IsScalarTower.of_algebraMap_eq (fun a => (hρ a).symm)
  have : DifferentialAlgebra K F := ⟨hd⟩
  let g : F ≃ₐ[K] F := { σ with commutes' := hσ }
  let G : automorphisms F := ⟨g,ht⟩
  exact nonresonant_variation B u hm hB hc G ι hι hfix P h0 h1 α hα hi z hz hmove R hR hu

end
end BinomialPowerSums.SeedDual
