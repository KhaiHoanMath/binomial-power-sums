import BinomialPowerSums.HigherFormalLog
import BinomialPowerSums.FifthFrobeniusBlock

/-!
# Distinct derivatives of a logarithmic solution

For a Taylor expression `g + f log z` with `f(0) ≠ 0`, the logarithm-free
part of `zⁿ Dⁿ(g + f log z)` has nonzero constant term for every positive
`n`. Consequently two different derivatives cannot satisfy the same
proportionality with a Taylor coefficient as the derivatives of `f`.
This is a local power-series statement, proved without analytic limits.
-/

namespace BinomialPowerSums.FormalLog

open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "E" => QuarticJet.Frobenius.LogField
local notation "embed" => QuarticJet.Frobenius.embed
local notation "logarithm" => QuarticJet.Frobenius.logarithm
local notation "Dlog" => QuarticJet.Frobenius.logDerivative

/-- Realization of a Taylor pair in the constructed formal logarithm field. -/
def realizePair (p : Pair ℂ) : E := embed p.1 + embed p.2 * logarithm

private theorem realizePair_sub (p q : Pair ℂ) :
    realizePair (p-q) = realizePair p-realizePair q := by
  change embed (p.1-q.1)+embed (p.2-q.2)*logarithm = _
  simp only [realizePair,map_sub]
  ring

private theorem realizePair_nat_smul (k : ℕ) (p : Pair ℂ) :
    realizePair ((k : ℂ) • p) = (k : E)*realizePair p := by
  change embed ((k : ℂ) • p.1)+embed ((k : ℂ) • p.2)*logarithm = _
  simp only [realizePair,PowerSeries.smul_eq_C_mul,
    map_mul,map_natCast]
  ring

private theorem realizePair_theta (p : Pair ℂ) :
    realizePair (theta p) = QuarticJet.Frobenius.logEuler (realizePair p) := by
  simp only [realizePair,theta,map_add,Derivation.leibniz,
    QuarticJet.Frobenius.logEuler_embed,QuarticJet.Frobenius.logEuler_logarithm,
    smul_eq_mul,mul_one,QuarticJet.Frobenius.theta]
  ring

/-- Falling Euler powers realize the ordinary derivatives after clearing
the corresponding power of the local parameter. -/
theorem realizePair_fallingTheta (n : ℕ) (p : Pair ℂ) :
    realizePair (fallingTheta n p) =
      QuarticJet.Frobenius.coefficient QuarticJet.x^n*(Dlog^[n]) (realizePair p) := by
  rw [← FifthFrobenius.fallingLog_derivative]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fallingTheta,realizePair_sub,realizePair_theta,realizePair_nat_smul,ih,
      FifthFrobenius.fallingLog]

/-- The logarithmic coefficient differentiates as an ordinary Taylor series. -/
theorem fallingTheta_snd (n : ℕ) (p : Pair ℂ) :
    (fallingTheta n p).2 = X^n*((PowerSeries.derivative ℂ)^[n]) p.2 := by
  ext m
  have h := (fallingTheta_coeff n m (p.2,0)).1
  rw [fallingTheta_taylor] at h
  have h' : coeff m (X^n*((PowerSeries.derivative ℂ)^[n]) p.2) =
      (fallingPolynomial n).eval (m : ℂ)*coeff m p.2 := by
    simpa only [map_zero,mul_zero,add_zero] using h
  exact ((fallingTheta_coeff n m p).2).trans h'.symm

/-- Clearing the poles of a positive derivative leaves a nonzero constant
in its logarithm-free coefficient. -/
theorem fallingTheta_fst_constant_ne_zero (p : Pair ℂ)
    (hp : constantCoeff p.2 ≠ 0) (n : ℕ) (hn : 0 < n) :
    constantCoeff (fallingTheta n p).1 ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa [fallingTheta,theta] using hp
    | succ n =>
      have hi := ih (by omega)
      have hn' : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      have hs : constantCoeff (fallingTheta (n+1) p).2 = 0 := by
        rw [fallingTheta_snd]
        simp
      change constantCoeff (X*PowerSeries.derivative ℂ (fallingTheta (n+1) p).1 +
        (fallingTheta (n+1) p).2 - ((n+1 : ℕ) : ℂ) • (fallingTheta (n+1) p).1) ≠ 0
      simpa only [map_sub,map_add,map_mul,constantCoeff_X,zero_mul,zero_add,hs,
        constantCoeff_smul,smul_eq_mul,zero_sub] using neg_ne_zero.mpr (mul_ne_zero hn' hi)

/-- A nontrivial logarithmic solution and its Taylor logarithmic coefficient
cannot share a proportionality between different derivatives when the
proportionality coefficient is itself a Taylor series. -/
theorem no_common_taylor_derivative_ratio (p : Pair ℂ)
    (hp : constantCoeff p.2 ≠ 0) {k l : ℕ} (hkl : k < l) (a : ℂ⟦X⟧)
    (hseed : ((PowerSeries.derivative ℂ)^[l]) p.2 =
      a*((PowerSeries.derivative ℂ)^[k]) p.2)
    (hlog : (Dlog^[l]) (realizePair p) = embed a*(Dlog^[k]) (realizePair p)) : False := by
  let b : ℂ⟦X⟧ := a*X^(l-k)
  have hsum : l-k+k = l := Nat.sub_add_cancel (by omega)
  have he : realizePair (fallingTheta l p) = embed b*realizePair (fallingTheta k p) := by
    rw [realizePair_fallingTheta,realizePair_fallingTheta,hlog]
    dsimp only [b]
    rw [map_mul,map_pow]
    change _ = (embed a*QuarticJet.Frobenius.coefficient QuarticJet.x^(l-k))*
      (QuarticJet.Frobenius.coefficient QuarticJet.x^k*(Dlog^[k]) (realizePair p))
    rw [show QuarticJet.Frobenius.coefficient QuarticJet.x^l =
      QuarticJet.Frobenius.coefficient QuarticJet.x^(l-k)*
        QuarticJet.Frobenius.coefficient QuarticJet.x^k by rw [← pow_add,hsum]]
    ring
  have hs : (fallingTheta l p).2 = b*(fallingTheta k p).2 := by
    rw [fallingTheta_snd,fallingTheta_snd,hseed]
    dsimp only [b]
    rw [show (X^l : ℂ⟦X⟧) = X^(l-k)*X^k by rw [← pow_add,hsum]]
    ring
  have hfirst : (fallingTheta l p).1 = b*(fallingTheta k p).1 := by
    have hi : Function.Injective embed :=
      QuarticJet.Frobenius.coefficient.injective.comp emb_injective
    apply hi
    rw [map_mul]
    simp only [realizePair,hs,map_mul] at he
    linear_combination he
  have hz : constantCoeff (fallingTheta l p).1 = 0 := by
    rw [hfirst]
    simp [b,show l-k ≠ 0 by omega]
  exact fallingTheta_fst_constant_ne_zero p hp l (by omega) hz

end
end BinomialPowerSums.FormalLog
