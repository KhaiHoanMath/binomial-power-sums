import BinomialPowerSums.OrdinarySecondDigitSides
import BinomialPowerSums.CoincidentDigitContraction

/-!
# The two-digit deformation modulo a prime square

At a carry-free entry indexed by `p*c+k`, the binomial and deformation
corrections have the same antisymmetric factor `T`. Their sum contains
the linear polynomial `D X - c`. The low-digit sum of that factor
vanishes in every ordinary row and every even signed row. In odd signed
rows the extra term is retained, with its precise high-digit weight.
-/

namespace BinomialPowerSums.Coincident.OrdinarySquare

open Finset PowerSeries Companions Companions.OddBlocks LucasRelations
noncomputable section
variable {p a b c k r : ℕ} {D : R p} {w : ℕ → R p} {e : ℤ}

def scalar (e : ℤ) (p r b : ℕ) : R p :=
  ∑ k ∈ range (b+1), (e:R p)^k * A p r b k

def correction (e : ℤ) (p r b : ℕ) : R p :=
  ∑ k ∈ range (b+1), (e:R p)^k * A p r b k * B p r b k

def skew (e : ℤ) (p r b : ℕ) : R p :=
  ∑ k ∈ range (b+1), (e:R p)^k * A p r b k * T p r b k

/-- The high-digit insertion left by the two first-order corrections. -/
def marked (e : ℤ) (r a : ℕ) (D : R p) (v : ℕ → R p) : PowerSeries (R p) :=
  ∑ c ∈ range (a+1), (C D * X - C (c:R p)) * (C ((e:R p)^c) * term r a v c)

private theorem expand (e : ℤ) (r a : ℕ) (v : ℕ → R p) :
    row e r a v = ∑ c ∈ range (a+1), C ((e:R p)^c) * term r a v c := by
  simp [row,term,A,mul_assoc]

private theorem sign_lift (he : e^p=e) (k c : ℕ) :
    (e:R p)^(p*c+k) = (e:R p)^c * (e:R p)^k := by
  rw [pow_add, pow_mul, ← Int.cast_pow, he]

private theorem combine (p : ℕ) (a c D u v B T : R p) (x : PowerSeries (R p)) :
    C (u*v*(1+(p:R p)*(a*B-c*T))) * (x * (1+C ((p:R p)*D*T)*X)) =
      (C v + C ((p:R p)*a)*C (v*B) + C (p:R p)*C (v*T)*(C D*X-C c)) * (C u * x) := by
  have hnil : C (p : R p)^2 = 0 := by rw [← map_pow, nil, map_zero]
  simp only [map_mul, map_add, map_one, map_sub]
  linear_combination
    (C u*C v*(C a*C B-C c*C T)*x*C D*C T*X) * hnil

private theorem entry (hp : p.Prime) (ho : 2 < p) (hb : b < p)
    (hw : Cleared p (p*a+b) D w) (he : e^p=e) (hc : c ≤ a) (hk : k ≤ b) :
    C ((e:R p)^(p*c+k)) * term r (p*a+b) w (p*c+k) =
      (C ((e:R p)^k * A p r b k) +
        C ((p:R p)*a)*C ((e:R p)^k * A p r b k * B p r b k) +
        C (p:R p)*C ((e:R p)^k * A p r b k * T p r b k)*(C D*X-C (c:R p))) *
      (C ((e:R p)^c) * term r a (contract p w) c) := by
  rw [term, sign_lift he, A_digits hp hb hc hk, sides_digits hp ho hb hw hc hk, ← mul_assoc,
    ← map_mul, term, ← mul_assoc (C ((e:R p)^c)), ← map_mul C ((e:R p)^c)]
  rw [show ((e:R p)^c * (e:R p)^k) * (A p r a c * A p r b k *
      (1 + p * (a * B p r b k - c * T p r b k))) =
      ((e:R p)^c * A p r a c) * ((e:R p)^k * A p r b k) *
        (1 + p * (a * B p r b k - c * T p r b k)) by ring]
  exact combine _ _ _ _ _ _ _ _ _

private theorem carry_zero (hp : p.Prime) (hr : 2 ≤ r) (hb : b < p)
    (hk : k < p) (hbk : b < k) (c : ℕ) (w : ℕ → R p) :
    term r (p*a+b) w (p*c+k) = 0 := by
  have hz : ((p*a+b).choose (p*c+k) : ZMod p) = 0 := by
    simpa only [pow_one,Nat.choose_eq_zero_of_lt hbk,Nat.cast_zero,zero_mul] using
      choose_primePower_blocks p 1 a c b k hp (by simpa) (by simpa)
  have hc := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hd := (pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd hc r)
  have h : A p r (p*a+b) (p*c+k) = 0 := by
    rw [A, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hd
  rw [term,h,map_zero,zero_mul]

private theorem block (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (hb : b < p)
    (hw : Cleared p (p*a+b) D w) (he : e^p=e) (hc : c ≤ a) :
    (∑ k ∈ range p, C ((e:R p)^(p*c+k)) * term r (p*a+b) w (p*c+k)) =
      C (scalar e p r b + p*a*correction e p r b) *
        (C ((e:R p)^c) * term r a (contract p w) c) +
      C ((p:R p)*skew e p r b) * ((C D*X-C (c:R p)) *
        (C ((e:R p)^c) * term r a (contract p w) c)) := by
  have hcut : (∑ k ∈ range p, C ((e:R p)^(p*c+k)) * term r (p*a+b) w (p*c+k)) =
      ∑ k ∈ range (b+1), C ((e:R p)^(p*c+k)) * term r (p*a+b) w (p*c+k) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hb)
    intro k hk hn
    have hbk : b < k := by simp only [mem_range] at hn; omega
    rw [carry_zero hp hr hb (mem_range.mp hk) hbk c w, mul_zero]
  rw [hcut, sum_congr rfl (fun k hk ↦ entry (r := r) hp ho hb hw he hc (mem_range_succ_iff.mp hk))]
  rw [← Finset.sum_mul, sum_add_distrib, sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, ← map_sum]
  rw [← scalar, ← correction, ← skew, map_add]
  simp only [map_mul]
  ring

/-- A second-order Lucas identity for the full formal deformation. -/
theorem row_digits (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (hb : b < p)
    (hw : Cleared p (p*a+b) D w) (he : e^p=e) :
    row e r (p*a+b) w =
      C (scalar e p r b + p*a*correction e p r b) * row e r a (contract p w) +
      C ((p:R p)*skew e p r b) * marked e r a D (contract p w) := by
  have ht : row e r (p*a+b) w =
      ∑ k ∈ range (p*(a+1)), C ((e:R p)^k) * term r (p*a+b) w k := by
    rw [expand]
    apply sum_subset (range_mono (by rw [Nat.mul_succ]; omega))
    intro k _ hk
    have hnk : p*a+b < k := by simpa using hk
    simp [term,A,Nat.choose_eq_zero_of_lt hnk,show r ≠ 0 by omega]
  rw [ht,sum_blocks,expand,marked,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun c hc ↦ block hp ho hr hb hw he (mem_range_succ_iff.mp hc)

/-- The antisymmetric component cancels in the ordinary row. -/
theorem ordinary_digits (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (hb : b < p)
    (hw : Cleared p (p*a+b) D w) :
    row 1 r (p*a+b) w =
      C ((ordinary r b:R p) + p*a*S p r b) * row 1 r a (contract p w) := by
  rw [row_digits hp ho hr hb hw (by simp : (1:ℤ)^p=1)]
  have hz : skew 1 p r b = 0 := by simpa [skew] using deformation_zero p r b
  have hs : scalar 1 p r b = (ordinary r b:R p) := by simp [scalar,A,ordinary]
  have hc : correction 1 p r b = S p r b := by simp [correction,S]
  rw [hz,hs,hc,mul_zero,map_zero,zero_mul,add_zero]

/-- For a signed row of either parity the second term is weighted by
the first coefficient of the low-digit deformation. -/
theorem signed_digits (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (hb : b < p)
    (hw : Cleared p (p*a+b) D w) :
    row (-1) r (p*a+b) w =
      C ((signedRow r b:R p) + p*a*correction (-1) p r b) * row (-1) r a (contract p w) +
      C ((p:R p)*Q p r b) * marked (-1) r a D (contract p w) := by
  rw [row_digits hp ho hr hb hw ((hp.odd_of_ne_two (by omega)).neg_one_pow)]
  have hs : scalar (-1) p r b = (signedRow r b:R p) := by simp [scalar,A,signedRow]
  have hq : skew (-1) p r b = Q p r b := by simp [skew,A,Q,OddBlocks.A]
  rw [hs,hq]

end
end BinomialPowerSums.Coincident.OrdinarySquare
