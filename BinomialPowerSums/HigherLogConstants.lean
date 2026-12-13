import BinomialPowerSums.FormalLogExtension
import BinomialPowerSums.PrimeJetResidue
import BinomialPowerSums.LaurentExpansionDerivative

/-!
# Constants of the formal logarithm field

If the prescribed logarithm derivative has no primitive in the coefficient
field, adjoining a transcendental logarithm introduces no constants. The
Laurent-series specialization applies this criterion to `d(log x)/dx=1/x`.
-/

namespace BinomialPowerSums.FormalLog.Constants

open Polynomial
open scoped Differential LaurentSeries PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

section General
variable {F : Type*} [Field F] [Differential F] [CharZero F]

omit [CharZero F] in
private theorem polynomial_coefficient (v : F) (p : Polynomial F) (n : ℕ) :
    (Differential.implicitDeriv (C v) p).coeff n =
      (p.coeff n)′ + v * (p.coeff (n+1) * (n+1)) := by
  simp [Differential.implicitDeriv,Polynomial.coeff_derivative]

omit [CharZero F] in
private theorem monic_degree_drop (v : F) (p : Polynomial F) (hp : p.Monic) :
    (Differential.implicitDeriv (C v) p).degree < p.degree := by
  rw [Polynomial.degree_eq_natDegree hp.ne_zero,Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  rw [polynomial_coefficient,Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := n+1) (by omega),zero_mul,
    mul_zero,add_zero]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [← Polynomial.leadingCoeff,hp]
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp

omit [CharZero F] in
private theorem leading_constant (v : F) (p : Polynomial F)
    (hp : Differential.implicitDeriv (C v) p = 0) : p.leadingCoeff′ = 0 := by
  have h := congrArg (fun q : Polynomial F => q.coeff p.natDegree) hp
  rw [polynomial_coefficient,Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := p.natDegree+1) (by omega),zero_mul,
    mul_zero,add_zero,Polynomial.coeff_zero] at h
  exact h

/-- A polynomial killed by the logarithm derivative has degree zero,
provided the prescribed derivative has no primitive in the coefficient field. -/
theorem polynomial_constant (v : F) (hv : ∀ a : F, a′ ≠ v) (p : Polynomial F)
    (hp : Differential.implicitDeriv (C v) p = 0) : p = C (p.coeff 0) := by
  by_cases hz : p = 0
  · simp [hz]
  apply Polynomial.eq_C_of_natDegree_eq_zero
  by_contra hn
  have hd : 0 < p.natDegree := Nat.pos_of_ne_zero hn
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hz
  have hnat : (p.natDegree : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have htop := leading_constant v p hp
  have hlow := congrArg (fun q : Polynomial F => q.coeff (p.natDegree-1)) hp
  rw [polynomial_coefficient,show p.natDegree-1+1 = p.natDegree by omega,
    Polynomial.coeff_natDegree,Polynomial.coeff_zero] at hlow
  have hcast : (p.natDegree-1 : ℕ)+1 = p.natDegree := by omega
  have hcastF : (p.natDegree-1 : ℕ) + (1 : F) = p.natDegree := by exact_mod_cast hcast
  rw [hcastF] at hlow
  have hden : ((p.natDegree : F) * p.leadingCoeff)′ = 0 := by
    simp [htop]
  apply hv (-p.coeff (p.natDegree-1) / ((p.natDegree : F)*p.leadingCoeff))
  rw [Derivation.leibniz_div_const _ _ _ hden]
  simp only [map_neg,smul_eq_mul]
  field_simp [hnat,hl]
  linear_combination -hlow

/-- A primitive transcendental extension introduces no new constants if
the prescribed derivative has no primitive in the original field. -/
theorem no_new_constants (v : F) (hv : ∀ a : F, a′ ≠ v)
    (f : Extension F) (hf : derivative F v f = 0) :
    ∃ a : F, a′ = 0 ∧ f = algebraMap F (Extension F) a := by
  let p := f.num
  let q := f.denom
  let D := Differential.implicitDeriv (C v)
  let A := algebraMap (Polynomial F) (Extension F)
  have hq : A q ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hid : f * A q = A p :=
    (eq_div_iff hq).mp (RatFunc.num_div_denom f).symm
  have hd : f * A (D q) = A (D p) := by
    have h := congrArg (derivative F v) hid
    simpa only [A,D,Derivation.leibniz,derivative_polynomial,hf,smul_eq_mul,mul_zero,add_zero]
      using h
  have hcross : D p * q = p * D q := by
    apply RatFunc.algebraMap_injective F
    change A (D p*q) = A (p*D q)
    rw [map_mul,map_mul,← hd,← hid]
    ring
  have hdvd : q ∣ D q := by
    apply (RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left
    rw [← hcross]
    exact dvd_mul_left q (D p)
  have hdq : D q = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt hdvd (monic_degree_drop v q (RatFunc.monic_denom f))
  have hqc : q = C (q.coeff 0) := polynomial_constant v hv q hdq
  have hqone : q = 1 := by
    have hmonic : q.Monic := RatFunc.monic_denom f
    rw [hqc,Polynomial.Monic,Polynomial.leadingCoeff_C] at hmonic
    rw [hqc,hmonic,map_one]
  have hdp : D p = 0 := by
    have hzero : A (D p) = 0 := by rw [← hd,hdq,map_zero,mul_zero]
    exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp hzero
  have hpc : p = C (p.coeff 0) := polynomial_constant v hv p hdp
  refine ⟨p.coeff 0,?_,?_⟩
  · have hconst := leading_constant v p hdp
    have hlead : p.leadingCoeff = p.coeff 0 := by
      calc
        p.leadingCoeff = (C (p.coeff 0)).leadingCoeff := congrArg Polynomial.leadingCoeff hpc
        _ = _ := Polynomial.leadingCoeff_C _
    rwa [hlead] at hconst
  · have hh : f = A p := by simpa only [hqone,map_one,mul_one] using hid
    calc
      f = A p := hh
      _ = A (C (p.coeff 0)) := congrArg A hpc
      _ = _ := RatFunc.algebraMap_C _

end General

section Laurent
open PrimeJet CompanionJets

abbrev Laurent := LaurentSeries ℂ
local instance : Differential Laurent := ⟨laurentD⟩
local instance : CharZero Laurent :=
  charZero_of_injective_algebraMap (algebraMap ℂ Laurent).injective

theorem inverse_parameter_has_no_primitive (r : Laurent) :
    r′ ≠ (PrimeJet.emb PowerSeries.X)⁻¹ := by
  intro hr
  have hx : PrimeJet.emb PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff _ PrimeJet.emb_injective).mpr PowerSeries.X_ne_zero
  apply PrimeJet.no_primitive (1 : PowerSeries ℂ) (by simp) r
  change PrimeJet.emb PowerSeries.X * r′ * PrimeJet.emb 1 = 1
  rw [hr,map_one,mul_one,mul_inv_cancel₀ hx]

theorem laurent_derivative (r : Laurent) :
    r′ = LaurentSeries.derivative ℂ r := by
  apply CentralBinomialGeometry.eq_laurentDerivative_of_powerSeries laurentD
  exact PrimeJet.deriv_emb

/-- The kernel of Laurent differentiation consists exactly of complex constants. -/
theorem laurent_constant (r : Laurent) (hr : r′ = 0) :
    r = algebraMap ℂ Laurent (r.coeff 0) := by
  rw [laurent_derivative] at hr
  ext n
  by_cases hn : n = 0
  · subst n
    simp [LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  · have hd := congrArg (fun s : Laurent => s.coeff (n-1)) hr
    have hcoeff : (LaurentSeries.derivative ℂ r).coeff (n-1) = (n : ℂ)*r.coeff n := by
      simp [zsmul_eq_mul]
    rw [hcoeff,HahnSeries.coeff_zero] at hd
    have hnc : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hz : r.coeff n = 0 := (mul_eq_zero.mp hd).resolve_left hnc
    simp [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,hn,hz]

/-- Adjoining a formal logarithm to the complex Laurent field leaves
the constant field exactly equal to the complex numbers. -/
theorem logarithm_constants (f : Extension Laurent)
    (hf : derivative Laurent (PrimeJet.emb PowerSeries.X)⁻¹ f = 0) :
    ∃ c : ℂ, f = algebraMap ℂ (Extension Laurent) c := by
  obtain ⟨a,ha,rfl⟩ := no_new_constants (PrimeJet.emb PowerSeries.X)⁻¹
    inverse_parameter_has_no_primitive f hf
  refine ⟨a.coeff 0,?_⟩
  calc
    algebraMap Laurent (Extension Laurent) a =
        algebraMap Laurent (Extension Laurent) (algebraMap ℂ Laurent (a.coeff 0)) :=
      congrArg (algebraMap Laurent (Extension Laurent)) (laurent_constant a ha)
    _ = _ := (IsScalarTower.algebraMap_apply ℂ Laurent (Extension Laurent) _).symm

end Laurent
end
end BinomialPowerSums.FormalLog.Constants
