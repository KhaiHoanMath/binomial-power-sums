import BinomialPowerSums.SeedPairDescent
import BinomialPowerSums.SeedTranscendence

/-! # A two-series independence test

For two Lucas series any algebraic relation already yields a rational
quotient of two distinct monomials. A first-order obstruction for one
series and slow divergence for the other can rule out these quotients.
-/
namespace BinomialPowerSums.LucasRelations
open Filter DifferentialBound
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem BoundedDigits.mul {f g : ℤ⟦X⟧} {m n : ℕ}
    (hf : BoundedDigits f m) (hg : BoundedDigits g n) :
    BoundedDigits (f*g) (m+n) := by
  filter_upwards [hf,hg] with p hp hq pp
  obtain ⟨A,hA,ha⟩ := hp pp
  obtain ⟨B,hB,hb⟩ := hq pp
  refine ⟨A*B, Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hA hB).trans_eq
    (Nat.mul_add ..).symm), ?_⟩
  rw [map_mul,Polynomial.coe_mul,map_mul]
  exact (congrArg₂ (· * ·) ha hb).trans (mul_mul_mul_comm ..)

def complexSeries : ℤ⟦X⟧ →+* LaurentSeries ℂ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map (Int.castRingHom ℂ))

private theorem algebraic_poly (P : Polynomial ℤ) :
    IsAlgebraic (RatFunc ℂ) (complexSeries (P : ℤ⟦X⟧)) := by
  let ρ := Int.castRingHom ℂ
  change IsAlgebraic (RatFunc ℂ) ((PowerSeries.map ρ (P : ℤ⟦X⟧) : ℂ⟦X⟧) : LaurentSeries ℂ)
  rw [← Polynomial.polynomial_map_coe, RatFunc.coe_coe]
  exact isAlgebraic_algebraMap _

private theorem cs_inj : Function.Injective complexSeries := by
  intro f g h
  apply PowerSeries.map_injective (Int.castRingHom ℂ) (fun a b h ↦ Int.cast_injective (α := ℂ) h)
  exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) h

private theorem quotient {f g : ℤ⟦X⟧} (hf : f ≠ 0) (hg : g ≠ 0)
    (a b i j : ℕ) (h : j < i) (P Q : Polynomial ℤ) (hp : P ≠ 0)
    (he : (P : ℤ⟦X⟧) * (f^a * g^i) = (Q : ℤ⟦X⟧) * (f^b * g^j)) :
    IsAlgebraic (RatFunc ℂ) (complexSeries f ^ a * complexSeries g ^ (i-j) /
      complexSeries f ^ b) := by
  have hc : (P : ℤ⟦X⟧) * (f^a * g^(i-j)) = (Q : ℤ⟦X⟧) * f^b := by
    apply mul_right_cancel₀ (pow_ne_zero j hg)
    rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel h.le, he, mul_assoc]
  have hp' := (map_ne_zero_iff _ cs_inj).mpr (Polynomial.coe_eq_zero_iff.not.mpr hp)
  have hf' := pow_ne_zero b ((map_ne_zero_iff _ cs_inj).mpr hf)
  have hh := congrArg complexSeries hc
  simp only [map_mul, map_pow] at hh
  have hdiv : IsAlgebraic (RatFunc ℂ) (complexSeries (Q : ℤ⟦X⟧) / complexSeries (P : ℤ⟦X⟧)) := by
    rw [div_eq_mul_inv]
    exact (algebraic_poly Q).mul (algebraic_poly P).inv
  convert hdiv using 1
  rw [div_eq_div_iff hf' hp', mul_comm _ (complexSeries (P : ℤ⟦X⟧))]
  exact hh

theorem independent_of_quotients {f g : ℤ⟦X⟧} (hf : Digits f) (hg : Digits g)
    (hf0 : PowerSeries.constantCoeff f = 1) (hg0 : PowerSeries.constantCoeff g = 1)
    (ho : ¬ HasRationalOrderAtMost 1 (PowerSeries.map (Int.castRingHom ℚ) f))
    (ht : ∀ a b n : ℕ, 0 < n → Transcendental (RatFunc ℂ)
      (complexSeries f ^ a * complexSeries g ^ n / complexSeries f ^ b)) :
    AlgebraicIndependent (RatFunc ℂ) ![complexSeries f,complexSeries g] := by
  by_contra hn
  obtain ⟨d,e,hi,P,hp,he⟩ := descend_pair f g hn
  let E (i : ℕ) := if h : i < d+1 then e ⟨i,h⟩ else (0,0)
  let F (i : ℕ) := f ^ (E i).1 * g ^ (E i).2
  have hu : ∀ i, PowerSeries.constantCoeff (F i) = 1 := by simp [F,hf0,hg0]
  have hv (i) : ∃ m, BoundedDigits (F i) m :=
    ⟨_, (hf.powers _).mul (hg.powers _)⟩
  have hw : ∑ i, (P i : ℤ⟦X⟧) * F i.val = 0 := by
    simpa only [F,E,dif_pos (Fin.isLt _)] using he
  obtain ⟨i,j,hi',hj',hne,U,V,hU,hV,h⟩ := rational_quotient hu hv ⟨d,le_rfl,P,hp,hw⟩
  have hE : E i ≠ E j := by
    unfold E
    rw [dif_pos (by omega),dif_pos (by omega)]
    exact fun he ↦ hne (congrArg Fin.val (hi he))
  have hf' : f ≠ 0 := by intro h; simp [h] at hf0
  have hg' : g ≠ 0 := by intro h; simp [h] at hg0
  unfold F at h
  rcases lt_trichotomy (E i).2 (E j).2 with hl|hl|hl
  · exact ht _ _ _ (Nat.sub_pos_of_lt hl) (quotient hf' hg' _ _ _ _ hl V U hV h.symm)
  · rw [hl, ← mul_assoc, ← mul_assoc] at h
    exact ho (power_ratio f hf0 _ _ (fun h ↦ hE (Prod.ext h hl)) U V hU hV
      (mul_right_cancel₀ (pow_ne_zero _ hg') h))
  · exact ht _ _ _ (Nat.sub_pos_of_lt hl) (quotient hf' hg' _ _ _ _ hl U V hU h)

end
end BinomialPowerSums.LucasRelations
