import BinomialPowerSums.SeedDualTranslate

/-!
# Explicit quadratic local variation at a simple leading zero

In the coordinate z = c − x² an odd power x^m realizes the indicial
exponent m/2. The formal deck transformation changes its sign and
fixes all Taylor solutions. This criterion uses just polynomial data
of an annihilator at the least order.
-/

namespace BinomialPowerSums.SeedDual

open PeriodSubquotient ComplexSeed SeedGalois
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open FifthComplex SeedJordan QuarticJet.Frobenius PrimeJet
open scoped LaurentSeries Polynomial
local instance halfCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance halfDiffL : Differential L := ⟨CompanionJets.laurentD⟩
attribute [local instance] signedAlgebra signedDifferential
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
local notation "x₀" => QuarticJet.x

def taylorInclusion : ℂ⟦X⟧ →ₐ[ℂ] E :=
  { signedLaurent.toRingHom.comp emb with
    commutes' := by
      intro a
      change signedLaurent (emb (algebraMap ℂ ℂ⟦X⟧ a)) = _
      rw [← signedLaurent.commutes,LaurentSeries.algebraMap_apply]
      exact congrArg signedLaurent (HahnSeries.ofPowerSeries_C a) }

theorem taylor_diff (p : ℂ⟦X⟧) :
    taylorInclusion (PowerSeries.derivative ℂ p) = (taylorInclusion p)′ := by
  change signedLaurent (emb _) = signedDerivative (signedLaurent (emb p))
  rw [signedLaurent_derivative,deriv_emb]

theorem taylor_fixed (p : ℂ⟦X⟧) :
    halfTurn (taylorInclusion p) = taylorInclusion p := by
  change halfTurn (coefficient (signedPull (emb p))) = _
  rw [halfTurn_coefficient,deck_signedPull]
  rfl

private theorem exponent (m : ℕ) :
    taylorInclusion PowerSeries.X * (coefficient x₀ ^ m)′ =
      algebraMap ℂ E ((m:ℂ)/2) * (coefficient x₀ ^ m) := by
  have hx : taylorInclusion PowerSeries.X = -(coefficient x₀)^2 := by
    change coefficient (signedPull x₀) = _
    rw [signedPull_x,map_neg,map_pow]
  have hn : coefficient x₀ ≠ 0 := (map_ne_zero_iff _ coefficient.injective).mpr QuarticJet.x_ne
  rw [hx,map_div₀,map_natCast,map_ofNat]
  change _ * signedDerivative _ = _
  cases m with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ k =>
    rw [signedDerivative,Derivation.smul_apply,smul_eq_mul,Derivation.leibniz_pow,
      logDerivative_x,Nat.succ_sub_one]
    simp only [nsmul_eq_mul,smul_eq_mul,pow_succ,Nat.cast_succ]
    field_simp

private theorem moved {m : ℕ} (hm : Odd m) : halfTurn (coefficient x₀ ^ m) ≠ coefficient x₀ ^ m := by
  rw [map_pow,halfTurn_coefficient,deck_x,map_neg,hm.neg_pow]
  have hn : coefficient x₀ ≠ 0 := (map_ne_zero_iff _ coefficient.injective).mpr QuarticJet.x_ne
  exact neg_ne_self.mpr (pow_ne_zero _ hn)

private theorem half_noninteger {m : ℕ} (hm : Odd m) (k : ℤ) : (m:ℂ)/2 ≠ k := by
  intro he
  rw [div_eq_iff (by norm_num : (2:ℂ) ≠ 0)] at he
  have h : (m:ℤ) = k * 2 := by exact_mod_cast he
  obtain ⟨i,hi⟩ := hm
  omega

def atPoint (c : ℂ) : K →+* E :=
  signedMap.comp (FormalLog.translation ℂ c).toRingHom

theorem atPoint_constant (c a : ℂ) :
    atPoint c (algebraMap ℂ K a) = algebraMap ℂ E a := by
  change signedMap (FormalLog.translation ℂ c (algebraMap ℂ K a)) = _
  rw [FormalLog.translation_coefficient,signedMap_constant]

theorem atPoint_derivative (c : ℂ) (a : K) :
    (atPoint c a)′ = atPoint c a′ := by
  change signedDerivative (signedMap (FormalLog.translation ℂ c a)) =
    signedMap (FormalLog.translation ℂ c a′)
  rw [signedMap_derivative,translate_parameter]

theorem atPoint_fixed (c : ℂ) (a : K) :
    halfTurn (atPoint c a) = atPoint c a :=
  halfTurn.commutes (FormalLog.translation ℂ c a)

theorem atPoint_polynomial (c : ℂ) (p : ℂ[X]) :
    taylorInclusion (Polynomial.taylor c p : ℂ⟦X⟧) = atPoint c (algebraMap ℂ[X] K p) := by
  change signedLaurent (emb (Polynomial.taylor c p : ℂ⟦X⟧)) =
    signedMap (FormalLog.translation ℂ c (algebraMap ℂ[X] K p))
  rw [FormalLog.translation,IsFractionRing.algEquivOfAlgEquiv_algebraMap,signedMap_apply]
  change _ = signedLaurent (((Polynomial.taylor c p : ℂ[X]) : K) : L)
  rw [← RatFunc.coe_coe]
  rfl

theorem local_constants (a : E) : a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ E c := by
  refine ⟨signed_constants,?_⟩
  rintro ⟨c,rfl⟩
  rw [← signedMap_constant]
  change signedDerivative _ = 0
  rw [signedMap_derivative,RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,parameter_polynomial,
    Polynomial.derivative_C,map_zero,map_zero]

/-- A minimal equation with a simple leading zero and last indicial
root m/2 for m odd and positive produces a rank-one Galois variation. -/
theorem half_integer_variation {d : ℕ} {G : Type} [Field G] [Algebra K G]
    [Algebra ℂ G] [Differential G] [IsScalarTower ℂ K G] [DifferentialAlgebra K G]
    (B : Frame (d+1) G) (u : ℕ → ℂ) (hm : Least u (d+1)) (hB : B.D = connection hm)
    (P : Fin (d+2) → ℂ[X]) (c : ℂ)
    (h0 : (P (Fin.last (d+1))).eval c = 0)
    (h1 : (P (Fin.last (d+1))).derivative.eval c ≠ 0)
    (m : ℕ) (ho : Odd m)
    (hi : (P (Fin.last d).castSucc).eval c +
      (P (Fin.last (d+1))).derivative.eval c * ((m:ℂ)/2 - d) = 0)
    (hu : ∑ i, (algebraMap ℂ[X] K (P i)) • jet u i.val = 0) :
    RankOneVariation B.image := by
  let Q (j) : ℂ⟦X⟧ := Polynomial.taylor c (P j)
  have hq0 (j) : PowerSeries.coeff 0 (Q j) = (P j).eval c := by
    simp [Q,Polynomial.taylor_coeff_zero]
  have hq1 (j) : PowerSeries.coeff 1 (Q j) = (P j).derivative.eval c := by
    simp [Q,Polynomial.taylor_coeff_one]
  refine local_variation B u hm hB local_constants (atPoint c)
    (atPoint_constant c) (atPoint_derivative c)
    halfTurn.toRingEquiv (atPoint_fixed c) halfTurn_derivative
    taylorInclusion taylor_diff taylor_fixed Q ?_ ?_ _ (half_noninteger ho) ?_
    _ (exponent m) (moved ho) (fun j => algebraMap ℂ[X] K (P j)) (fun j =>
      atPoint_polynomial c (P j)) hu
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hq0,h0]
  · rw [hq1]
    exact h1
  · rw [hq0,hq1]
    exact hi

end
end BinomialPowerSums.SeedDual
