import BinomialPowerSums.SeedDualResonance
import BinomialPowerSums.SeedDualHalf

/-! # Realization of a resonant logarithmic solution -/

namespace BinomialPowerSums.SeedDual

open PeriodSubquotient ComplexSeed SeedGalois
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open FormalLog
variable {d : ℕ} {F : Type} [Field F] [Algebra ℂ F] [Differential F]

private def combine (ι : ℂ⟦X⟧ →ₐ[ℂ] F) (l : F) (p : Pair ℂ) : F :=
  ι p.1 + l * ι p.2

omit [Algebra ℂ F] in
private theorem euler_deriv (t x : F) (ht : t′ = 1) (k : ℕ) :
    t * (t^k * x)′ - (k:F) * (t^k * x) = t^(k+1) * x′ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Derivation.leibniz,Derivation.leibniz_pow,ht,Nat.succ_sub_one]
    simp only [smul_eq_mul,nsmul_eq_mul,pow_succ,Nat.cast_succ]
    ring

private theorem combine_derivative (ι : ℂ⟦X⟧ →ₐ[ℂ] F)
    (hι : ∀ p : ℂ⟦X⟧, ι (PowerSeries.derivative ℂ p) = (ι p)′)
    (l : F) (hl : ι PowerSeries.X * l′ = 1)
    (p : Pair ℂ) (k : ℕ) :
    combine ι l (fallingTheta k p) =
      ι PowerSeries.X ^ k * Differential.deriv^[k] (combine ι l p) := by
  have ht : (ι PowerSeries.X)′ = 1 := by rw [← hι,PowerSeries.derivative_X,map_one]
  induction k with
  | zero => simp [fallingTheta]
  | succ k ih =>
    rw [Function.iterate_succ_apply',← euler_deriv _ _ ht,← ih,fallingTheta]
    simp only [combine,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      theta,map_sub,map_add,map_mul,hι,map_smul,Derivation.leibniz]
    simp only [Algebra.smul_def,map_natCast]
    linear_combination -(ι (fallingTheta k p).2) * hl

theorem resonant_branch (ι : ℂ⟦X⟧ →ₐ[ℂ] F)
    (hι : ∀ p : ℂ⟦X⟧, ι (PowerSeries.derivative ℂ p) = (ι p)′)
    (l : F) (hl : ι PowerSeries.X * l′ = 1)
    (P : Fin (d+2) → ℂ⟦X⟧)
    (h0 : PowerSeries.constantCoeff (P (Fin.last (d+1))) = 0)
    (h1 : PowerSeries.coeff 1 (P (Fin.last (d+1))) ≠ 0)
    (m : ℕ) (hm : m < d)
    (hi : PowerSeries.coeff 0 (P (Fin.last d).castSucc) +
      PowerSeries.coeff 1 (P (Fin.last (d+1))) * ((m:ℂ)-d) = 0) :
    ∃ p : Pair ℂ, p.2 ≠ 0 ∧
      (∑ i, ι (P i) * Differential.deriv^[i.val] (ι p.1 + l * ι p.2)) = 0 := by
  obtain ⟨u,hu⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hc : PowerSeries.coeff 1 (P (Fin.last (d+1))) = PowerSeries.coeff 0 u := by rw [hu]; simp
  rw [hc] at h1 hi
  obtain ⟨p,hp,hsol⟩ := log_indicial P u h1 m hm hi
  refine ⟨p,hp,?_⟩
  have hne : ι PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff ι (injective_taylor ι hι)).mpr PowerSeries.X_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero d hne)
  obtain ⟨hA,hB⟩ := log_rows _ _ hsol
  have hh : ∑ i, ι (eulerNormal P u i) * combine ι l (fallingTheta i.val p) = 0 := by
    simp only [combine,mul_add,Finset.sum_add_distrib,mul_left_comm _ l]
    simp_rw [← map_mul,← map_sum,hA,← Finset.mul_sum,← map_sum,hB,map_zero,mul_zero,add_zero]
  rw [mul_zero,Finset.mul_sum,← hh]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht := congrArg ι (eulerNormal_term P u hu j 1)
  simp only [mul_one,map_mul,map_pow] at ht
  rw [combine_derivative _ hι _ hl,← mul_assoc (ι (eulerNormal P u j)),ht,mul_assoc]
  rfl

theorem resonant_local_variation {d : ℕ} {E F : Type} [Field E] [Field F] [Algebra K E]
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
    (m : ℕ) (hmd : m < d)
    (hi : PowerSeries.coeff 0 (P (Fin.last d).castSucc) +
      PowerSeries.coeff 1 (P (Fin.last (d+1))) * ((m:ℂ) - d) = 0)
    (z : F) (hz : ι PowerSeries.X * z′ = 1) (hmove : σ z ≠ z)
    (R : Fin (d+2) → K) (hR : ∀ j, ι (P j) = ρ (R j))
    (hu : ∑ i,R i • jet u i.val = 0) :
    RankOneVariation B.image := by
  let _ : Algebra K F := ρ.toAlgebra
  have : IsScalarTower ℂ K F := IsScalarTower.of_algebraMap_eq (fun a => (hρ a).symm)
  have : DifferentialAlgebra K F := ⟨hd⟩
  let g : F ≃ₐ[K] F := { σ with commutes' := hσ }
  let G : automorphisms F := ⟨g,ht⟩
  obtain ⟨p,hp,he⟩ := resonant_branch ι hι z hz P h0 h1 m hmd hi
  have hmoved : G.val (ι p.1 + z * ι p.2) ≠ ι p.1 + z * ι p.2 := by
    change σ _ ≠ _
    rw [map_add,map_mul,hfix,hfix]
    exact fun h => hmove (mul_right_cancel₀
      ((map_ne_zero_iff ι (injective_taylor ι hι)).mpr hp) (add_left_cancel h))
  have hr : R (Fin.last (d+1)) ≠ 0 := by
    intro h
    have ha := hR (Fin.last (d+1))
    rw [h,map_zero,← map_zero ι] at ha
    exact h1 (by rw [injective_taylor ι hι ha,map_zero])
  refine simple_variation B u hm hB (Nat.succ_pos _) hc G _ hmoved
    (minimal_local u hm R hr hu _ ?_) ι hι hfix P h0 h1 R hR hu
  simp_rw [hR] at he
  exact he

open FifthComplex SeedJordan QuarticJet.Frobenius PrimeJet
open scoped LaurentSeries Polynomial
local instance logCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance logDiffL : Differential L := ⟨CompanionJets.laurentD⟩
attribute [local instance] signedAlgebra signedDifferential
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
local notation "x₀" => QuarticJet.x

private theorem log_primitive : taylorInclusion PowerSeries.X * (logarithm + logarithm)′ = 1 := by
  have hx : taylorInclusion PowerSeries.X = -(coefficient x₀)^2 := by
    change coefficient (signedPull x₀) = _
    rw [signedPull_x,map_neg,map_pow]
  have hn : coefficient x₀ ≠ 0 := (map_ne_zero_iff _ coefficient.injective).mpr QuarticJet.x_ne
  have h : logDerivative logarithm = (coefficient x₀)⁻¹ := by
    rw [logarithm,QuarticJet.Frobenius.logDerivative,FormalLog.derivative_log]
    exact map_inv₀ coefficient x₀
  rw [hx]
  change _ * signedDerivative _ = _
  rw [signedDerivative,Derivation.smul_apply,smul_eq_mul,map_add,h]
  field_simp
  ring

private theorem log_moved : halfTurn (logarithm + logarithm) ≠ logarithm + logarithm := by
  rw [map_add,halfTurn_log]
  intro he
  have h : (2:E) = 0 := by linear_combination he
  exact two_ne_zero h

/-- A minimal equation with a simple leading zero and last indicial
root an integer m between zero and d−1 produces a rank-one Galois variation. -/
theorem integral_variation {d : ℕ} {G : Type} [Field G] [Algebra K G]
    [Algebra ℂ G] [Differential G] [IsScalarTower ℂ K G] [DifferentialAlgebra K G]
    (B : Frame (d+1) G) (u : ℕ → ℂ) (hm : Least u (d+1)) (hB : B.D = connection hm)
    (P : Fin (d+2) → ℂ[X]) (c : ℂ)
    (h0 : (P (Fin.last (d+1))).eval c = 0)
    (h1 : (P (Fin.last (d+1))).derivative.eval c ≠ 0)
    (m : ℕ) (ho : m < d)
    (hi : (P (Fin.last d).castSucc).eval c +
      (P (Fin.last (d+1))).derivative.eval c * ((m:ℂ) - d) = 0)
    (hu : ∑ i, (algebraMap ℂ[X] K (P i)) • jet u i.val = 0) :
    RankOneVariation B.image := by
  let Q (j) : ℂ⟦X⟧ := Polynomial.taylor c (P j)
  have hq0 (j) : PowerSeries.coeff 0 (Q j) = (P j).eval c := by
    simp [Q,Polynomial.taylor_coeff_zero]
  have hq1 (j) : PowerSeries.coeff 1 (Q j) = (P j).derivative.eval c := by
    simp [Q,Polynomial.taylor_coeff_one]
  refine resonant_local_variation B u hm hB local_constants (atPoint c)
    (atPoint_constant c) (atPoint_derivative c)
    halfTurn.toRingEquiv (atPoint_fixed c) halfTurn_derivative
    taylorInclusion taylor_diff taylor_fixed Q ?_ ?_ m ho ?_
    _ log_primitive log_moved (fun j => algebraMap ℂ[X] K (P j)) (fun j =>
      atPoint_polynomial c (P j)) hu
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hq0,h0]
  · rw [hq1]
    exact h1
  · rw [hq0,hq1]
    exact hi
/-- A common test at the critical exponent (r−3)/2 of a seed,
simultaneously for the logarithmic and quadratic cases. -/
theorem critical_variation {d : ℕ} {G : Type} [Field G] [Algebra K G]
    [Algebra ℂ G] [Differential G] [IsScalarTower ℂ K G] [DifferentialAlgebra K G]
    (B : Frame (d+1) G) (u : ℕ → ℂ) (hm : Least u (d+1)) (hB : B.D = connection hm)
    (P : Fin (d+2) → ℂ[X]) (c : ℂ)
    (h0 : (P (Fin.last (d+1))).eval c = 0)
    (h1 : (P (Fin.last (d+1))).derivative.eval c ≠ 0)
    (r : ℕ) (hr : 3 ≤ r) (hd : r-3 < 2*d)
    (hi : (P (Fin.last d).castSucc).eval c +
      (P (Fin.last (d+1))).derivative.eval c * (((r:ℂ)-3)/2 - d) = 0)
    (hu : ∑ i, (algebraMap ℂ[X] K (P i)) • jet u i.val = 0) :
    RankOneVariation B.image := by
  rw [show (r:ℂ)-3 = ((r-3:ℕ):ℂ) by rw [Nat.cast_sub hr]; norm_num] at hi
  rcases Nat.even_or_odd (r-3) with ⟨m,hm'⟩ | ho
  · apply integral_variation B u hm hB P c h0 h1 m (by omega) _ hu
    rw [hm',Nat.cast_add,show ((m:ℂ)+m)/2 = m by ring] at hi
    exact hi
  · exact half_integer_variation B u hm hB P c h0 h1 _ ho hi hu

end
end BinomialPowerSums.SeedDual
