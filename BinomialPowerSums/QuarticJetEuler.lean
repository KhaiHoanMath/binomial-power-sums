import BinomialPowerSums.QuarticJetRecurrence
import BinomialPowerSums.PrimeJetResidue

/-! # The quartic differential operator and its first integral -/

namespace BinomialPowerSums.QuarticJet

open PowerSeries PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc

noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

abbrev L := LaurentSeries ℂ
abbrev K := RatFunc ℂ
abbrev inc := algebraMap K L

local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def x : L := emb X
def δ : Derivation ℤ L L := x • laurentD
def p : L := 1 - 12*x - 64*x^2
def u : L := -6*x - 64*x^2
def w : L := 2*x + 30*x^2
def f : L := series (ordinaryCompanion 4 0)
def g : L := series (ordinaryCompanion 4 1)

def p₀ : ℂ⟦X⟧ := 1 - 12*X - 64*X^2
def u₀ : ℂ⟦X⟧ := -6*X - 64*X^2
def f₀ : ℂ⟦X⟧ := mk fun n ↦ (ordinary 4 n : ℂ)

theorem emb_p : emb p₀ = p := by simp only [p₀,p,x,map_sub,map_mul,map_pow,map_one,map_ofNat]
theorem emb_u : emb u₀ = u := by simp only [u₀,u,x,map_sub,map_mul,map_pow,map_neg,map_ofNat]
theorem emb_f : emb f₀ = f := by simp [f₀,f,series,emb]
@[simp] theorem cp : constantCoeff p₀ = 1 := by simp [p₀]
@[simp] theorem cu : constantCoeff u₀ = 0 := by simp [u₀]
@[simp] theorem cf : constantCoeff f₀ = 1 := by simp [f₀]

theorem x_ne : x ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr X_ne_zero
theorem p_ne : p ≠ 0 := by
  rw [← emb_p, map_ne_zero_iff _ emb_injective]
  intro h
  simpa [h] using cp
theorem f_ne : f ≠ 0 := by
  rw [← emb_f, map_ne_zero_iff _ emb_injective]
  intro h
  simpa [h] using cf

theorem δ_emb (s : ℂ⟦X⟧) : δ (emb s) = emb (X * derivative ℂ s) := by
  rw [δ,Derivation.smul_apply,smul_eq_mul,deriv_emb,map_mul]
  rfl

theorem δ_x : δ x = x := by rw [x,δ_emb,derivative_X,mul_one]
@[simp] theorem deriv_ofNat (d : Derivation ℤ L L) (n : ℕ) [n.AtLeastTwo] :
    d (OfNat.ofNat n) = 0 := d.map_natCast n

theorem δ_p : δ p = 2*u := by
  rw [p,map_sub,map_sub,δ.leibniz,δ.leibniz,deriv_ofNat δ 12,deriv_ofNat δ 64]
  simp [u,Derivation.leibniz_pow,smul_eq_mul,δ_x]
  ring
theorem δ_u : δ u = -6*x - 128*x^2 := by
  rw [u,map_sub,δ.leibniz,δ.leibniz,map_neg,deriv_ofNat δ 6,deriv_ofNat δ 64]
  simp [Derivation.leibniz_pow,smul_eq_mul,δ_x]
  ring
theorem δ_w : δ w = 2*x + 60*x^2 := by
  rw [w,map_add,δ.leibniz,δ.leibniz,deriv_ofNat δ 2,deriv_ofNat δ 30]
  simp [Derivation.leibniz_pow,smul_eq_mul,δ_x]
  ring

def op (y : L) := p*δ (δ (δ y)) + 3*u*δ (δ y) + (δ u-2*w)*δ y - δ w*y

private def e (s : ℂ⟦X⟧) := X * derivative ℂ s
private theorem coeff_e (n : ℕ) (s : ℂ⟦X⟧) : coeff n (e s) = n * coeff n s := by
  cases n with
  | zero => simp [e]
  | succ n => simp [e, coeff_derivative, mul_comm]

private def disc (i : ℕ) : ℂ := (ordinaryCompanion 4 i 1 : ℂ) - 2 * (ordinaryCompanion 4 i 0 : ℂ)

private theorem equation (i : ℕ) (hi : i < 2) :
    op (series (ordinaryCompanion 4 i)) = emb (X * C (disc i)) := by
  let s : ℂ⟦X⟧ := mk fun n ↦ (ordinaryCompanion 4 i n : ℂ)
  have h : e (e (e s)) -
      X * (C 12*e (e (e s)) + C 18*e (e s) + C 10*e s + C 2*s) -
      X * (X * (C 64*e (e (e s)) + C 192*e (e s) + C 188*e s + C 60*s)) =
      X * C (disc i) := by
    ext n
    match n with
    | 0 => simp [e]
    | 1 =>
      simp only [map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_e,coeff_zero_X_mul,s,coeff_mk]
      simp [disc]
    | n+2 =>
      have h' := congrArg (Rat.castHom ℂ) (recurrence i hi n)
      simp only [show ∀ a : ℚ, Rat.castHom ℂ a = (a : ℂ) from fun _ ↦ rfl] at h'
      push_cast at h'
      simp only [map_sub, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_C, coeff_e, s, coeff_mk,
        Nat.cast_succ, Nat.succ_ne_zero, if_false]
      linear_combination h'
  change op (emb s) = _
  rw [← h,op,δ_u,δ_w]
  simp only [δ_emb]
  simp only [e,p,u,w,x,map_sub,map_add,map_mul,map_ofNat]
  ring

theorem seed_ode : op f = 0 := by
  simpa [f,disc] using equation 0 (by decide)

theorem companion_ode : ∃ c : K, op g = inc c := by
  use ((Polynomial.X * Polynomial.C (disc 1) : Polynomial ℂ) : RatFunc ℂ)
  rw [g, equation 1 (by decide)]
  change _ = (((_ : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ)
  rw [← RatFunc.coe_coe, Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C]
  rfl

end
end BinomialPowerSums.QuarticJet
