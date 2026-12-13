import BinomialPowerSums.SeedLogTransfer

/-!
# Lifting bounded rational fractions from all large primes

A fixed numerator relation modulo every sufficiently large prime, whose
unknown polynomial has uniformly bounded degree, lifts to characteristic
zero. The proof uses the established finite-dimensional kernel transfer;
it does not choose or reduce inverses of integral power series.
-/

namespace BinomialPowerSums.LucasRelations

open Finset Polynomial Filter
open scoped PowerSeries
noncomputable section

/-- A bounded-degree modular numerator yields a rational proportionality
between the original integral power series. -/
theorem bounded_fraction_lift (f g : ℤ⟦X⟧) (P : ℤ[X]) (hP : P ≠ 0) (D : ℕ)
    (H : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ Q : Polynomial (ZMod p),
      Q.natDegree ≤ D ∧
      PowerSeries.map (Int.castRingHom (ZMod p)) ((P : ℤ⟦X⟧) * g) =
        (Q : (ZMod p)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod p)) f) :
    ∃ U V : ℤ[X], U ≠ 0 ∧ (U : ℤ⟦X⟧) * g = (V : ℤ⟦X⟧) * f := by
  let A (n : ℕ) : Option (Fin (D+1)) → ℤ
    | none => PowerSeries.coeff n ((P : ℤ⟦X⟧) * g)
    | some i => PowerSeries.coeff n (PowerSeries.X ^ i.val * f)
  have hex : ∃ v : Option (Fin (D+1)) → ℤ,
      v none ≠ 0 ∧ ∀ n, ∑ i, A n i * v i = 0 := by
    by_contra hn
    let w : Option (Fin (D+1)) → ℤ := fun i => if i = none then 1 else 0
    have hw (v : Option (Fin (D+1)) → ℤ)
        (hv : ∀ n, ∑ i, A n i * v i = 0) : ∑ i, w i * v i = 0 := by
      have hz : v none = 0 := by
        by_contra h
        exact hn ⟨v,h,hv⟩
      simp [w,hz]
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((linear_transfer_int A w hw).and H)
    obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes N
    let : Fact p.Prime := ⟨pp⟩
    obtain ⟨htrans,hmod⟩ := hN p hp
    obtain ⟨Q,hQ,he⟩ := hmod pp
    let v : Option (Fin (D+1)) → ZMod p
      | none => 1
      | some i => -Q.coeff i.val
    have hb : ∑ i : Fin (D+1), Polynomial.C (Q.coeff i.val) * Polynomial.X^i.val = Q := by
      rw [Fin.sum_univ_eq_sum_range (fun n => Polynomial.C (Q.coeff n) * Polynomial.X^n)]
      exact (Q.as_sum_range_C_mul_X_pow' (by omega)).symm
    have hker (n : ℕ) : ∑ i, (A n i : ZMod p) * v i = 0 := by
      rw [Fintype.sum_option]
      change ((PowerSeries.coeff n ((P : ℤ⟦X⟧) * g) : ℤ) : ZMod p) * 1 +
        ∑ i : Fin (D+1), ((PowerSeries.coeff n (PowerSeries.X^i.val*f) : ℤ) : ZMod p) *
          -Q.coeff i.val = 0
      have hh := congrArg (PowerSeries.coeff n) he
      rw [PowerSeries.coeff_map,← hb] at hh
      simp only [← Polynomial.coeToPowerSeries.ringHom_apply,Finset.sum_mul,map_sum] at hh
      simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,
        Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,
        PowerSeries.coeff_C_mul] at hh
      simp only [Int.coe_castRingHom] at hh
      rw [mul_one,hh]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      have hi := PowerSeries.coeff_map (Int.castRingHom (ZMod p)) n
        (PowerSeries.X^i.val*f)
      rw [map_mul,map_pow,PowerSeries.map_X] at hi
      simp only [Int.coe_castRingHom] at hi
      rw [hi]
      ring
    have hbad := htrans pp v hker
    simp [w,v] at hbad
  obtain ⟨v,hv,hker⟩ := hex
  let B : ℤ[X] := ∑ i : Fin (D+1), Polynomial.C (v (some i)) * Polynomial.X^i.val
  refine ⟨Polynomial.C (v none)*P,-B,mul_ne_zero (Polynomial.C_ne_zero.mpr hv) hP,?_⟩
  ext n
  rw [Polynomial.coe_mul,Polynomial.coe_C,mul_assoc,PowerSeries.coeff_C_mul,
    Polynomial.coe_neg,neg_mul,map_neg]
  apply eq_neg_of_add_eq_zero_left
  have hh := hker n
  rw [Fintype.sum_option] at hh
  dsimp only [B]
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply,Finset.sum_mul,map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,
    PowerSeries.coeff_C_mul]
  simpa only [A,mul_comm] using hh

end
end BinomialPowerSums.LucasRelations
