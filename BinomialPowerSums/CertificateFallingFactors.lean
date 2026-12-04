import BinomialPowerSums.CertificateConjugation
import BinomialPowerSums.RowSpecialization

/-! # Falling factors and coefficient linearity in a rational certificate -/

namespace BinomialPowerSums.RationalCertificate

open Polynomial Finset

noncomputable section

/-- In the summation coordinate of the top row, a shift downward by j
gives precisely the last j factors of the forward row denominator. -/
theorem forward_row_factor (r L j : ℕ) (hj : j≤L) :
    (Telescoping.falling ((row+(L:K))/2) r j).comp (X-C ((row+(L:K))/2)) =
      tailBlock r (L-j) L := by
  rw [Telescoping.falling,pow_comp,Polynomial.prod_comp,tailBlock,Nat.sub_sub_self hj,
    ← Finset.prod_pow,← Finset.prod_range_reflect (fun h => line (L-j+h+1)^r) j]
  apply prod_congr rfl
  intro h hh
  congr 1
  have hh' := mem_range.mp hh
  have he : L-j+(j-1-h)+1=L-h := by omega
  rw [sub_comp,C_comp,X_comp,he,line,Nat.cast_sub (by omega : h ≤ L)]
  simp only [map_add,map_sub]
  have hA : ((row+(L:K))/2)+((row+(L:K))/2) = row+L := by ring
  have hc := congrArg (C : K →+* K[X]) hA
  simp only [map_add] at hc
  linear_combination hc

@[simp] theorem translate_parameter (a : K) : translate (RatFunc.C a) = RatFunc.C a := by
  simpa only [RatFunc.algebraMap_C,taylor_C] using translate_emb (C a)

theorem differenceAt_add (ε : K) (r L : ℕ) (x y : F) :
    differenceAt ε r L (x+y) = differenceAt ε r L x + differenceAt ε r L y := by
  simp only [differenceAt,map_add]
  ring

theorem differenceAt_sub (ε : K) (r L : ℕ) (x y : F) :
    differenceAt ε r L (x-y) = differenceAt ε r L x - differenceAt ε r L y := by
  simp only [differenceAt,map_sub]
  ring

theorem differenceAt_K_mul (ε : K) (r L : ℕ) (a : K) (x : F) :
    differenceAt ε r L (RatFunc.C a*x) = RatFunc.C a*differenceAt ε r L x := by
  simp only [differenceAt,map_mul,translate_parameter]
  ring

theorem differenceAt_sum {ι : Type*} (ε : K) (r L : ℕ) (s : Finset ι) (f : ι → F) :
    differenceAt ε r L (∑ i ∈ s,f i) = ∑ i ∈ s, differenceAt ε r L (f i) := by
  simp [differenceAt,mul_sum,sum_sub_distrib]

end
end BinomialPowerSums.RationalCertificate
