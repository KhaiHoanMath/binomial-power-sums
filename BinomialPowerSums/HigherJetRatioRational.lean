import BinomialPowerSums.HigherJetQuotient
import BinomialPowerSums.BoundedFractionLift

/-!
# Rationality of algebraic ratios of higher Lucas derivatives

The degree of a later derivative of the digit polynomial is no larger
than the degree of an earlier derivative. This proves rationality of
an algebraic ratio in characteristic zero by a bounded modular lift.
-/

namespace BinomialPowerSums.LucasRelations

open Finset Polynomial Filter
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem complexSeries_injective : Function.Injective complexSeries := by
  intro f g h
  apply PowerSeries.map_injective (Int.castRingHom ℂ) (fun a b h => Int.cast_injective (α := ℂ) h)
  exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) h

private theorem constant_reduction_ne_zero (f : ℤ⟦X⟧)
    (hf : PowerSeries.constantCoeff f ≠ 0) {p : ℕ}
    (hp : (PowerSeries.constantCoeff f).natAbs < p) :
    PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom (ZMod p)) f) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change ((PowerSeries.constantCoeff f : ℤ) : ZMod p) ≠ 0
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro he
  have hd : p ∣ (PowerSeries.constantCoeff f).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr he
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hf) hd)

/-- If all sufficiently large prime reductions of a quotient are proper
polynomial fractions, algebraicity forces rationality. -/
theorem proper_relative_quotient_rational (f g : ℤ⟦X⟧)
    (hf : PowerSeries.constantCoeff f ≠ 0)
    (hd : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ A B : Polynomial (ZMod p),
      ∃ E : (ZMod p)⟦X⟧, B.natDegree ≤ A.natDegree ∧
        PowerSeries.map (Int.castRingHom (ZMod p)) f = (A : (ZMod p)⟦X⟧)*E ∧
        PowerSeries.map (Int.castRingHom (ZMod p)) g = (B : (ZMod p)⟦X⟧)*E)
    (ha : IsAlgebraic (RatFunc ℂ) (complexSeries g / complexSeries f)) :
    ∃ U V : ℤ[X], U ≠ 0 ∧ (U : ℤ⟦X⟧)*g = (V : ℤ⟦X⟧)*f := by
  have hfn : f ≠ 0 := fun h => hf (by rw [h,map_zero])
  obtain ⟨d,P,hP,he⟩ := quotient_integer_relation f g
    ((map_ne_zero_iff _ complexSeries_injective).mpr hfn) ha
  apply bounded_fraction_lift f g (P (Fin.last d)) hP (P (Fin.last d)).natDegree
  filter_upwards [hd,eventually_gt_atTop (PowerSeries.constantCoeff f).natAbs]
    with p hred hp pp
  let : Fact p.Prime := ⟨pp⟩
  let ρ := Int.castRingHom (ZMod p)
  let M := PowerSeries.map ρ
  obtain ⟨A,B,E,hdeg,hA,hB⟩ := hred pp
  have hu : IsUnit (M f) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (constant_reduction_ne_zero f hf hp))
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  let q := v*M g
  have hq : M f*q = M g := by
    dsimp only [q]
    rw [← mul_assoc,hv,one_mul]
  have hAE : (A : (ZMod p)⟦X⟧)*E ≠ 0 := hA ▸ hu.ne_zero
  obtain ⟨hAn,hEn⟩ := mul_ne_zero_iff.mp hAE
  have hfrac : (A : (ZMod p)⟦X⟧)*q = (B : (ZMod p)⟦X⟧) := by
    apply mul_right_cancel₀ hEn
    rw [mul_right_comm,← hA,hq,hB]
  have hpoly : ∑ i : Fin (d+1), ((P i).map ρ : (ZMod p)⟦X⟧)*q^i.val = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero d hu.ne_zero)
    rw [zero_mul,Finset.sum_mul]
    have hmap := congrArg M he
    simp only [map_sum,map_mul,map_pow,map_zero] at hmap
    refine Eq.trans (sum_congr rfl ?_) hmap
    intro i _
    rw [← Polynomial.polynomial_map_coe]
    rw [← hq]
    have hi : M f ^ d = M f ^ i.val * M f ^ (d-i.val) := by
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    rw [hi,mul_pow]
    ring
  obtain ⟨C,hC,hdegC⟩ := proper_fraction_degree_bound (fun i => (P i).map ρ)
    hpoly (Polynomial.coe_eq_zero_iff.not.mp hAn) hdeg hfrac
  refine ⟨C,hdegC.trans Polynomial.natDegree_map_le,?_⟩
  change M ((P (Fin.last d) : ℤ⟦X⟧)*g) = (C : (ZMod p)⟦X⟧)*M f
  rw [map_mul,← Polynomial.polynomial_map_coe,← hq]
  calc
    ((P (Fin.last d)).map ρ : (ZMod p)⟦X⟧)*(M f*q) =
        (((P (Fin.last d)).map ρ : (ZMod p)⟦X⟧)*q)*M f := by ring
    _ = _ := by rw [hC]

private theorem iterate_poly_degree {K : Type} [Field K] (A : K[X]) (n : ℕ) :
    ((Polynomial.derivative)^[n] A).natDegree ≤ A.natDegree := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)

/-- Algebraicity of a ratio of later to earlier derivatives of an integral
Lucas series forces an actual rational-function relation. -/
theorem Digits.derivative_quotient_rational {f : ℤ⟦X⟧} (hd : Digits f)
    (k l : ℕ) (hkl : k ≤ l)
    (hk : PowerSeries.constantCoeff ((PowerSeries.derivative ℤ)^[k] f) ≠ 0)
    (ha : IsAlgebraic (RatFunc ℂ)
      (complexSeries ((PowerSeries.derivative ℤ)^[l] f) /
        complexSeries ((PowerSeries.derivative ℤ)^[k] f))) :
    ∃ U V : ℤ[X], U ≠ 0 ∧
      (U : ℤ⟦X⟧)*(PowerSeries.derivative ℤ)^[l] f =
        (V : ℤ⟦X⟧)*(PowerSeries.derivative ℤ)^[k] f := by
  apply proper_relative_quotient_rational _ _ hk _ ha
  filter_upwards [hd] with p hp pp
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨A,_,he⟩ := hp pp
  let ρ := Int.castRingHom (ZMod p)
  let M := PowerSeries.map ρ
  let E := PowerSeries.expand p pp.ne_zero (M f)
  have hi (n : ℕ) : M ((PowerSeries.derivative ℤ)^[n] f) =
      ((Polynomial.derivative^[n] A) : (ZMod p)⟦X⟧)*E := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [Function.iterate_succ_apply',derivative_base_change,ih,
        Derivation.leibniz,smul_eq_mul,smul_eq_mul,
        show PowerSeries.derivative (ZMod p) E = 0 from derivative_expand_zero pp _,
        mul_zero,zero_add,PowerSeries.derivative_coe,Function.iterate_succ_apply',mul_comm]
  refine ⟨Polynomial.derivative^[k] A,Polynomial.derivative^[l] A,E,?_,hi k,hi l⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Nat.add_comm k n,Function.iterate_add_apply]
  exact iterate_poly_degree (Polynomial.derivative^[k] A) n

end
end BinomialPowerSums.LucasRelations
