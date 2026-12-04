import BinomialPowerSums.LeadingCertificate
import BinomialPowerSums.SpectralIdentification

/-! # All ordinary and alternating nodes of a cleared telescoping certificate -/

namespace BinomialPowerSums.LeadingCertificate

open Finset Polynomial Telescoping Spectra Characteristic

/-- The reciprocal-shift equation at each ordinary trigonometric node. -/
theorem ordinary_node_equation {m : ℕ} (r D : ℕ) (hr : 0<r)
    (c : Fin (m+1) → ℂ[X]) (S : Finset ℕ) (d : ℕ → ℂ[X])
    (hS : ∀ k∈S, width r 1 ≤ k) (hi : ScaledIdentity r 1 c S d)
    (hc : ∀ i, c i ≠ 0 → (c i).natDegree+r*i.val ≤ D) (k : Fin ((r+1)/2)) :
    ∑ i, topCoeff (c i) (r*i.val) D * ((2:ℂ)^(r*i.val)/(ordinaryValue r k:ℂ)^i.val) = 0 := by
  obtain ⟨hn,w,hw,hv⟩ := (mem_spectrum hr).mp (ordinary_mem_spectrum hr k)
  norm_num at hw hv
  have hnw : w ≠ -1 := by
    rintro rfl
    simp [zero_pow hr.ne'] at hv
    exact hn hv.symm
  have he := stationary_equation r 1 D hr (by decide) c S d hS hi
    (fun i h => by simpa using hc i h) w hnw (by simpa using hw)
  simp only [Nat.reduceSub,Nat.one_mul,div_pow] at he
  simpa only [pow_mul,hv] using he

/-- The reciprocal-shift equation at each normalized alternating node.
The coefficient `(-1)^i` is the sign from the outer alternating normalization. -/
theorem alternating_node_equation {m : ℕ} (r D : ℕ) (hr : 0<r)
    (c : Fin (m+1) → ℂ[X]) (S : Finset ℕ) (d : ℕ → ℂ[X])
    (hS : ∀ k∈S, width r 0 ≤ k) (hi : ScaledIdentity r 0 c S d)
    (hc : ∀ i, c i ≠ 0 → (c i).natDegree+r*(2*i.val) ≤ D) (k : Fin (r/2)) :
    ∑ i, topCoeff (c i) (r*(2*i.val)) D *
      ((-1:ℂ)^i.val * 2^(r*(2*i.val))/(alternatingValue r k:ℂ)^i.val) = 0 := by
  obtain ⟨hn,w,hw,hv⟩ := (mem_spectrum hr).mp (alternating_mem_spectrum hr k)
  norm_num at hw hv
  have hnw : w ≠ -1 := by
    rintro rfl
    simp [zero_pow (show 2*r ≠ 0 by omega)] at hv
    exact hn hv.symm
  have he := stationary_equation r 0 D hr (by decide) c S d hS hi hc w hnw (by simpa using hw)
  have H (i : ℕ) : ((2:ℂ)/(1+w))^(r*(2*i)) =
      (-1:ℂ)^i * 2^(r*(2*i)) / (alternatingValue r k : ℂ)^i := by
    have hh : (1+w)^(r*(2*i)) = ((1+w)^(2*r))^i := by rw [← pow_mul]; congr 1; ring
    rw [← hv,div_pow,hh,show -((1+w)^(2*r)) = (-1:ℂ)*((1+w)^(2*r)) by ring,mul_pow]
    field_simp
  simpa only [Nat.sub_zero,H] using he

end BinomialPowerSums.LeadingCertificate
