import BinomialPowerSums.SignedCriticalCertificate
import BinomialPowerSums.OrdinaryCriticalEquation

/-!
# Verifying all roots of a critical factor

The leading column and the indicial combination are divisible by a
common factor G. A Bézout identity with the derivative of the leading
column witnesses simplicity at every root of G. No choice of an
embedding of a number field is needed.
-/

namespace BinomialPowerSums.SignedRows

open PascalRows KroneckerCheck KroneckerCheck.Term
open scoped Polynomial
noncomputable section

variable {d r : ℕ}

noncomputable def leading (j : Fin (d+1)) : List (Fin (d+1) → ℤ) → Term
  | [] => 0
  | a::as => lit (a j) + u * leading j as

noncomputable def slope (j : Fin (d+1)) : List (Fin (d+1) → ℤ) → Term
  | [] => 0
  | _::as => leading j as + u * slope j as

theorem eval_leading (j : Fin (d+1)) (cs : List (Fin (d+1) → ℤ)) (z : ℂ) :
    (leading j cs).eval z 0 = (column j cs).eval z := by
  induction cs <;> simp_all [leading,column]

theorem eval_slope (j : Fin (d+1)) (cs : List (Fin (d+1) → ℤ)) (z : ℂ) :
    (slope j cs).eval z 0 = (column j cs).derivative.eval z := by
  induction cs <;> simp_all [slope,column,eval_leading,Polynomial.derivative_mul]

noncomputable def factor : List ℤ → ℂ[X]
  | [] => 0
  | a::as => Polynomial.C (a:ℂ) + Polynomial.X * factor as

theorem eval_factor (f : List ℤ) (z : ℂ) : (polynomial f).eval z 0 = (factor f).eval z := by
  induction f <;> simp_all [polynomial,factor]

theorem factor_cast (f : List ℤ) (z : ℤ) :
    (((polynomial f).eval z 0 : ℤ):ℂ) = (factor f).eval (z:ℂ) := by
  induction f <;> simp_all [polynomial,factor]

theorem exists_nonzero_root (f : List ℤ)
    (h0 : (polynomial f).eval (0:ℤ) 0 ≠ 0)
    (h1 : (polynomial f).eval (1:ℤ) 0 ≠ (polynomial f).eval (0:ℤ) 0) :
    ∃ z : ℂ, z ≠ 0 ∧ (factor f).eval z = 0 := by
  have hd : (factor f).degree ≠ 0 := by
    intro he
    apply h1
    apply Int.cast_injective (α:=ℂ)
    rw [factor_cast,factor_cast,Polynomial.eq_C_of_degree_eq_zero he,
      Polynomial.eval_C,Polynomial.eval_C]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (factor f) hd
  refine ⟨z,?_,hz⟩
  rintro rfl
  apply h0
  apply Int.cast_injective (α:=ℂ)
  rw [factor_cast,Int.cast_zero]
  exact hz

structure Witness where
  f : List ℤ
  p : List ℤ
  q : List ℤ
  a : List ℤ
  b : List ℤ
  n : ℤ

def indicial (r : ℕ) (cs : List (Fin (d+1) → ℤ)) : Term :=
  (1+1)*leading ⟨d-1,by omega⟩ cs + u*slope (Fin.last d) cs * lit ((r:ℤ)-1-2*d)

structure Valid (r : ℕ) (cs : List (Fin (d+1) → ℤ)) (w : Witness) : Prop where
  nz : w.n ≠ 0
  top : (leading (Fin.last d) cs - polynomial w.f * polynomial w.p).test = 0
  next : (indicial r cs - polynomial w.f * polynomial w.q).test = 0
  simple : (slope (Fin.last d) cs * polynomial w.a + polynomial w.f * polynomial w.b -
    lit w.n).test = 0

variable {cs : List (Fin (d+1) → ℤ)} {w : Witness} {z : ℂ} {s : ℕ → ℂ}

theorem Valid.critical (h : Valid r cs w) (hd : 0 < d) (he : act s cs = 0)
    (hz : z ≠ 0) (hf : (factor w.f).eval z = 0) :
    SeedGalois.CriticalEquation s r d z := by
  refine critical_of_rows hd hz cs he ?_ ?_ ?_
  · simpa only [eval_sub,eval_mul,eval_leading,eval_factor,hf,zero_mul,sub_zero]
      using Term.of_test h.top z 0
  · intro ha
    have h' := Term.of_test h.simple z 0
    simp only [eval_sub,eval_add,eval_mul,eval_slope,eval_lit,eval_factor,hf,ha,
      zero_mul,zero_add,zero_sub,neg_eq_zero,Int.cast_eq_zero] at h'
    exact h.nz h'
  · have h' := Term.of_test h.next z 0
    simp only [indicial,eval_sub,eval_add,eval_mul,eval_one,eval_u,eval_slope,eval_leading,
      eval_lit,eval_factor,hf,zero_mul,sub_zero] at h'
    push_cast at h'
    linear_combination h' / 2

theorem Valid.exists_critical (h : Valid r cs w) (hd : 0 < d) (he : act s cs = 0)
    (h0 : (polynomial w.f).eval (0:ℤ) 0 ≠ 0)
    (h1 : (polynomial w.f).eval (1:ℤ) 0 ≠ (polynomial w.f).eval (0:ℤ) 0) :
    ∃ z : ℂ, SeedGalois.CriticalEquation s r d z := by
  obtain ⟨z,hz,hh⟩ := exists_nonzero_root w.f h0 h1
  exact ⟨z,h.critical hd he hz hh⟩

end
end BinomialPowerSums.SignedRows
