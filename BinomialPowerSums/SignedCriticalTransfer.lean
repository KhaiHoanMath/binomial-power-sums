import BinomialPowerSums.SignedCriticalRows

/-! # Two successive Pascal steps in a normalized alternating series -/

namespace BinomialPowerSums.PascalRows

open Finset ComplexSeed
open scoped PowerSeries
noncomputable section

variable {r d : ℕ}

private theorem signed_add (r : ℕ) (p : ℂ → ℂ → ℂ) (c : Fin (d+1) → ℤ)
    (q : ℂ → ℂ) (hq : ∀ m, rowPoly c m = q (2*m)) :
    signedAcc r p + diag (alternatingSeries r) c =
      signedAcc r (fun m k => p m k + q m) := by
  ext n
  simp only [signedAcc,diag,PowerSeries.coeff_mk,map_add,weighted,alternatingSeries,alternating,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sum,Int.cast_natCast,hq,
    Nat.cast_mul,Nat.cast_ofNat,mul_add,sum_add_distrib]
  rw [mul_left_comm (q _),mul_sum _ _ (q _)]
  congr 2
  exact sum_congr rfl (fun k _ => mul_comm _ _)

private theorem even_lower (hr : 0 < r) (p a b : ℂ → ℂ → ℂ)
    (h0 : p 0 0 = 0)
    (h : ∀ m k, m^r*p m k = (m-k)^r*a m k + k^r*b m k) :
    signedAcc r p = PowerSeries.X * oddAcc r (fun m k => - transfer (-1) a b m k) := by
  ext n
  cases n with
  | zero => simp [signedAcc,weighted,h0]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [signedAcc,oddAcc,PowerSeries.coeff_mk,show 2*(n+1) = 2*n+1+1 by omega]
    rw [lower (-1) hr p a b h]
    simp [weighted,pow_succ,Finset.sum_neg_distrib]

private theorem odd_lower (hr : 0 < r) (p a b : ℂ → ℂ → ℂ)
    (h : ∀ m k, m^r*p m k = (m-k)^r*a m k + k^r*b m k) :
    oddAcc r p = signedAcc r (transfer (-1) a b) := by
  ext n
  simp only [signedAcc,oddAcc,PowerSeries.coeff_mk,lower (-1) hr p a b h]

/-- The first reduction picks up a minus sign from the normalization.
The second reduction passes to the preceding even row. -/
theorem signed_step (hr : 0 < r) (p a b u v : ℂ → ℂ → ℂ)
    (c : Fin (d+1) → ℤ) (cs : List (Fin (d+1) → ℤ))
    (q : ℂ → ℂ) (hq : ∀ m, rowPoly c m = q (2*m))
    (h0 : p 0 0 + q 0 = 0)
    (h : ∀ m k, m^r*(p m k + q m) = (m-k)^r*a m k + k^r*b m k)
    (h' : ∀ m k, m^r * (- transfer (-1) a b m k) = (m-k)^r*u m k + k^r*v m k)
    (tail : signedAcc r (transfer (-1) u v) + act (alternatingSeries r) cs = 0) :
    signedAcc r p + act (alternatingSeries r) (c::cs) = 0 := by
  rw [act,← add_assoc,signed_add r p c q hq,
    even_lower hr (fun m k => p m k + q m) a b h0 h,
    odd_lower hr (fun m k => - transfer (-1) a b m k) u v h',← mul_add,tail,mul_zero]

theorem signed_initial (r : ℕ) (f : ℂ⟦X⟧)
    (h : signedAcc r (fun _ _ => 0) + f = 0) : f = 0 := by
  have he : signedAcc r (fun _ _ => 0) = 0 := by ext; simp [signedAcc,weighted]
  rwa [he,zero_add] at h

end
end BinomialPowerSums.PascalRows
