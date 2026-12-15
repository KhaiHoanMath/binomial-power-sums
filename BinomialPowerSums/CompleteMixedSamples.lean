import BinomialPowerSums.CompleteMixedSpeedRank

/-!
# Coefficient certificates for the slope criterion

The certificates are rational tables. Each line checks the defining
convolution against the seed, the first deformation coefficient and
the logarithmic Euler derivative. No inverse power series needs to
be evaluated by the decision procedure.
-/

namespace BinomialPowerSums.CompleteMixed.Samples

open Finset PowerSeries Coincident DigitTangent HarmonicDigits AperyConstants Companions
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 600000

def H (n : ℕ) := ∑ i ∈ range n, reciprocalWeight i

def D (n : ℕ) := ∑ i ∈ range n, reciprocalWeight i ^ 2

private def Jet (f : ℚ⟦X⟧) (a b : ℚ) :=
  coeff 0 f = 1 ∧ coeff 1 f = a ∧ coeff 2 f = (a^2+b)/2

private theorem jet_mul {x y : ℚ⟦X⟧} {a b c d : ℚ} (hx : Jet x a b) (hy : Jet y c d) :
    Jet (x*y) (a+c) (b+d) := by
  have h (n : ℕ) := (coeff_mul (n:=n) x y).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n)
  simp only [Jet,h,Finset.sum_range_succ,sum_range_zero,hx.1,hy.1,hx.2.1,hy.2.1,hx.2.2,
    hy.2.2,Nat.reduceSub,zero_add,one_mul,mul_one]
  refine ⟨trivial,?_,?_⟩ <;> ring

private theorem jet_one : Jet 1 0 0 := by norm_num [Jet,coeff_one]

private theorem jet_pow {x : ℚ⟦X⟧} {a b : ℚ} (hx : Jet x a b) (r : ℕ) :
    Jet (x^r) (r*a) (r*b) := by
  induction r with
  | zero => simpa using jet_one
  | succ r ih => rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]; exact jet_mul ih hx

private theorem jet_side (w : ℕ → ℚ) (n : ℕ) :
    Jet (side w n) (∑ i ∈ range n,w i) (∑ i ∈ range n,w i ^ 2) := by
  induction n with
  | zero => simpa [side] using jet_one
  | succ n ih =>
    rw [show side w (n+1) = side w n * geometric (w n) by simp [side,prod_range_succ],
      sum_range_succ,sum_range_succ]
    apply jet_mul ih
    simp [Jet]

def line (r n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), (n.choose k : ℚ)^r *
    (((r:ℚ)*(H k-H (n-k)))^2 + r*(D k+D (n-k))) / 2

theorem line_eq (r n : ℕ) : ordinaryCompanion r 1 n = line r n := by
  change coeff 2 (row 1 r n reciprocalWeight) = _
  rw [row,map_sum,line]
  apply sum_congr rfl
  intro k _
  have h := jet_pow (jet_mul (jet_side reciprocalWeight k)
    (jet_side (fun i ↦ -reciprocalWeight i) (n-k))) r
  have hc (a : ℤ) : (a:ℚ⟦X⟧) = C (a:ℚ) := by simp
  rw [hc,coeff_C_mul,h.2.2]
  simp [H,D,sub_eq_add_neg]
  ring

def conv (f g : ℕ → ℚ) (n : ℕ) :=
  ∑ k ∈ range (n+1), f k * g (n-k)

def agrees (d : ℕ) (f : ℚ⟦X⟧) (g : ℕ → ℚ) :=
  ∀ i ≤ d, coeff i f = g i

theorem convolution {d : ℕ} {f g : ℚ⟦X⟧} {a b : ℕ → ℚ}
    (hf : agrees d f a) (hg : agrees d g b) :
    agrees d (f*g) (conv a b) := by
  intro i hi
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,conv]
  apply sum_congr rfl
  intro k hk
  rw [hf k ((mem_range_succ_iff.mp hk).trans hi),hg _ (by omega)]

private theorem cancel {d : ℕ} {f g : ℚ⟦X⟧} {a b c : ℕ → ℚ}
    (h₀ : coeff 0 f = 1) (hf : agrees d f a)
    (h : agrees d (f*g) c) (he : ∀ n ≤ d,conv a b n = c n) : agrees d g b := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hh := (h i hi).trans (he i hi).symm
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,conv,
      Finset.sum_range_succ',Finset.sum_range_succ',← hf 0 (by omega),h₀,one_mul,
      one_mul,Nat.sub_zero] at hh
    apply add_left_cancel (a:=∑ x ∈ range i, coeff (x+1) f * coeff (i-(x+1)) g)
    refine hh.trans (congrArg (· + b i) ?_)
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [hf _ (by omega),ih _ (by omega) (by omega)]

def seedLine (r n : ℕ) : ℚ := ordinary r n

def derivLine (h : ℕ → ℚ) (n : ℕ) : ℚ := (if n=0 then 1 else 0) + n*h n

theorem check {r d : ℕ} (h x v : ℕ → ℚ)
    (hh : ∀ n ≤ d, conv (seedLine r) h n = harmonicCorrection r n)
    (hx : ∀ n ≤ d, conv (seedLine r) x n = line r n)
    (hv : ∀ n ≤ d, conv (derivLine h) v n = n * x n) :
    agrees d (normalized r) h ∧ agrees d (firstSlope r) v := by
  have h₀ : coeff 0 (seed r) = 1 := by simp
  have hs : agrees d (seed r) (seedLine r) := fun _ _ ↦ coeff_seed _ _
  have hu : agrees d (normalized r) h := by
    apply cancel h₀ hs _ hh
    rw [seed_normalized]
    exact fun _ _ ↦ coeff_harmonic _ _
  have hx' : agrees d (ratio r 1) x := by
    apply cancel h₀ hs _ hx
    rw [ratio,seed_quotient]
    intro n _
    rw [raw,coeff_mk,←line_eq]
    rfl
  refine ⟨hu,cancel (f:=logSpeed r) (by rw [coeff_zero_eq_constantCoeff_apply,logSpeed_constant])
    ?_ ?_ hv⟩
  · intro n hn
    rw [logSpeed,map_add,coeff_one,coeff_euler,hu _ hn,derivLine]
  · intro n hn
    rw [mul_comm,firstSlope_eq,coeff_euler,hx' _ hn]

end
end BinomialPowerSums.CompleteMixed.Samples
