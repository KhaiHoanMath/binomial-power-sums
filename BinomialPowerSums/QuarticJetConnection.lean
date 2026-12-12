import BinomialPowerSums.QuarticJetEuler

/-! # Symmetric square and successive primitives

The polarized quadratic form differentiates to the third-order operator
paired with either argument. Its value on the seed is zero. The resulting
Riccati equation reduces the inhomogeneous second row to three first-order
equations over the seed field.
-/

namespace BinomialPowerSums.QuarticJet

open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def M (a b : L) : L :=
  p*(a*δ (δ b) - δ a * δ b + δ (δ a)*b) + u*(a*δ b + δ a*b) - 2*w*a*b

theorem δ_M (a b : L) : δ (M a b) = a*op b + b*op a := by
  simp only [M,op,map_add,map_sub,Derivation.leibniz,smul_eq_mul,δ_p,deriv_ofNat δ 2]
  ring

theorem null_seed : M f f = 0 := by
  let e (s : ℂ⟦X⟧) := X * derivative ℂ s
  let r := p₀*(f₀*e (e f₀) - e f₀ * e f₀ + e (e f₀)*f₀) +
    u₀*(f₀*e f₀ + e f₀*f₀) - 2*(2*X+30*X^2)*f₀*f₀
  have he : M f f = emb r := by
    rw [M, ← emb_f, ← emb_p, ← emb_u]
    simp only [δ_emb]
    simp only [r,e,w,x,map_add,map_sub,map_mul,map_pow,map_ofNat]
  have hh : X * derivative ℂ r = 0 := by
    apply emb_injective
    rw [← δ_emb, ← he, δ_M, seed_ode]
    simp
  rw [he]
  apply (map_eq_zero_iff _ emb_injective).mpr
  ext n
  cases n with
  | zero => simp [r,e]
  | succ n =>
    have h := congrArg (coeff (n+1)) hh
    rw [coeff_succ_X_mul, coeff_derivative, map_zero] at h
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

def a : L := u/p
def b : L := w/p
def t : L := δ f / f
def h : L := g / f
def v : L := δ g - t*g
def j : L := M f g

theorem δ_f : δ f = t*f := by rw [t,div_mul_cancel₀ _ f_ne]

theorem δ_p' : δ p = 2*a*p := by
  rw [δ_p,a,mul_assoc,div_mul_cancel₀ _ p_ne]

theorem δ_t : δ t = b - a*t - t^2/2 := by
  have hp := p_ne
  have hf := f_ne
  unfold t b a
  rw [δ.leibniz_div]
  simp only [smul_eq_mul]
  have hq := null_seed
  unfold M at hq
  field_simp
  linear_combination hq

theorem δ_h : δ h = v / f := by
  unfold h v
  rw [δ.leibniz_div,δ_f]
  simp only [smul_eq_mul]
  field_simp [f_ne]

theorem δ_v : δ v = j / (p*f) - a*v := by
  have hp := p_ne
  have hf := f_ne
  unfold v
  rw [map_sub,δ.leibniz,δ_t]
  simp only [smul_eq_mul,j,M,b,a]
  unfold t
  have hq := null_seed
  unfold M at hq
  field_simp
  linear_combination -g * hq

theorem δ_j : ∃ c : K, δ j = inc c * f := by
  obtain ⟨c,hc⟩ := companion_ode
  refine ⟨c,?_⟩
  rw [j,δ_M,seed_ode,hc,mul_zero,add_zero,mul_comm]

end
end BinomialPowerSums.QuarticJet
