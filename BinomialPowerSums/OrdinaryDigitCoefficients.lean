import BinomialPowerSums.DigitFactors
import BinomialPowerSums.BinaryForms

/-! # Homogeneous coefficients of a two-parameter ordinary digit block -/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Finset PowerSeries Companions
noncomputable section

private abbrev Form := MvPolynomial (Fin 2) ℚ
private abbrev ev (a v : ℚ) := MvPolynomial.eval ![a,v]

/-- In each series degree, the two scalar parameters enter by a binary form
of exactly that degree (the zero form is allowed). -/
def Lifted (F : ℚ → ℚ → PowerSeries ℚ) : Prop :=
  ∀ d, ∃ p : Form, p.IsHomogeneous d ∧ ∀ a v : ℚ, ev a v p = coeff d (F a v)

private theorem lift_add {f g : ℚ → ℚ → PowerSeries ℚ} (hf : Lifted f) (hg : Lifted g) :
    Lifted (fun a v => f a v + g a v) := by
  intro d
  obtain ⟨p,hp,ep⟩ := hf d
  obtain ⟨q,hq,eq⟩ := hg d
  exact ⟨p+q,hp.add hq,fun a v => by simp only [map_add,ep,eq]⟩

/-- Products preserve homogeneity in the digit parameters. -/
theorem lift_mul {f g : ℚ → ℚ → PowerSeries ℚ} (hf : Lifted f) (hg : Lifted g) :
    Lifted (fun a v => f a v * g a v) := by
  choose p hp ep using hf
  choose q hq eq using hg
  intro d
  refine ⟨∑ ij ∈ antidiagonal d, p ij.1 * q ij.2,
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun ij hij => ?_),fun a v => ?_⟩
  · exact (mem_antidiagonal.mp hij) ▸ (hp ij.1).mul (hq ij.2)
  · rw [PowerSeries.coeff_mul,map_sum]
    exact sum_congr rfl (fun ij _ => by rw [map_mul,ep,eq])

/-- Constant series have homogeneous digit coefficients. -/
theorem lift_const (x : ℚ) : Lifted (fun _ _ => C x) := by
  intro d
  by_cases hd : d=0
  · subst d
    exact ⟨MvPolynomial.C x,MvPolynomial.isHomogeneous_C _ x,fun a v => by simp [ev]⟩
  · exact ⟨0,MvPolynomial.isHomogeneous_zero _ _ d,fun a v => by simp [coeff_C,hd]⟩

private theorem lift_geometric (p : Form) (hp : p.IsHomogeneous 1) :
    Lifted (fun a v => geometric (ev a v p)) := by
  intro d
  exact ⟨p^d,by simpa using hp.pow d,fun a v => by simp⟩

private theorem lift_linearX (p : Form) (hp : p.IsHomogeneous 1) :
    Lifted (fun a v => C (ev a v p) * X) := by
  intro d
  by_cases hd : d=1
  · subst d
    exact ⟨p,hp,fun a v => by simp⟩
  · exact ⟨0,MvPolynomial.isHomogeneous_zero _ _ d,fun a v => by simp [coeff_C_mul,coeff_X,hd]⟩

private theorem lift_pow {f : ℚ → ℚ → PowerSeries ℚ} (hf : Lifted f) (n : ℕ) :
    Lifted (fun a v => f a v^n) := by
  induction n with
  | zero => simpa using lift_const 1
  | succ n h => simpa only [pow_succ] using lift_mul h hf

/-- Finite sums preserve homogeneity in the digit parameters. -/
theorem lift_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ → ℚ → PowerSeries ℚ)
    (h : ∀ i ∈ s, Lifted (f i)) : Lifted (fun a v => ∑ i ∈ s, f i a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lift_const 0
  | insert i s hi ih =>
    simpa only [sum_insert hi] using lift_add (h i (mem_insert_self ..))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem lift_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ → ℚ → PowerSeries ℚ)
    (h : ∀ i ∈ s, Lifted (f i)) : Lifted (fun a v => ∏ i ∈ s, f i a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lift_const 1
  | insert i s hi ih =>
    simpa only [prod_insert hi] using lift_mul (h i (mem_insert_self ..))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- The deformation of each digit column admits homogeneous coefficients. -/
theorem lift_column (r b t : ℕ) :
    Lifted (fun a v => digitSeries a ((a+v)/2) r b t) := by
  let U : Form := MvPolynomial.X 0
  let V : Form := MvPolynomial.X 1
  have hU : U.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ _
  have hV : V.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ _
  unfold digitSeries
  apply lift_pow
  apply lift_mul
  · apply lift_mul
    · apply lift_prod
      intro h _
      apply lift_add (by simpa using lift_const 1)
      simpa [ev,U,mul_comm] using lift_linearX (MvPolynomial.C (reciprocalWeight h)*U) (hU.C_mul _)
    · unfold side
      apply lift_prod
      intro h _
      let T := MvPolynomial.C (-(reciprocalWeight h)/2) * (U+V)
      have hT : T.IsHomogeneous 1 := (hU.add hV).C_mul _
      convert lift_geometric T hT using 1
      funext a v
      congr 1
      simp [T,U,V,ev]
      ring
  · unfold side
    apply lift_prod
    intro h _
    let T := MvPolynomial.C (-(reciprocalWeight h)/2) * (U-V)
    have hT : T.IsHomogeneous 1 := (hU.sub hV).C_mul _
    convert lift_geometric T hT using 1
    funext a v
    congr 1
    simp [T,U,V,ev]
    ring

/-- Substituting a scaled first parameter into a recurrence coefficient preserves its grading. -/
theorem lift_parameter_scaled (P : Polynomial ℚ) (b : ℕ) (c : ℚ) :
    Lifted (fun a _ => ((P.comp (Polynomial.C (b:ℚ)+Polynomial.C (c*a)*Polynomial.X):Polynomial ℚ):PowerSeries ℚ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.add_comp,Polynomial.coe_add] using lift_add hp hq
  | monomial k x =>
    have hlin := lift_linearX (MvPolynomial.C c * MvPolynomial.X 0 : Form) ((MvPolynomial.isHomogeneous_X ℚ _).C_mul _)
    have h : Lifted (fun a _ => (C (b:ℚ)+C (c*a)*X)) :=
      lift_add (lift_const _) (by simpa [ev] using hlin)
    simpa only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.pow_comp,Polynomial.X_comp,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,
      Polynomial.coe_add,Polynomial.coe_X] using lift_mul (lift_const x) (lift_pow h k)

/-- Recentered parameters `U=a`, `V=2j−a` make every Taylor coefficient
of the entire low-digit recurrence residual a homogeneous binary polynomial. -/
theorem digitResidual_lifted {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b : ℕ) :
    Lifted (fun a v => digitResidual P r b a ((a+v)/2)) := by
  unfold digitResidual
  apply lift_sum
  intro i _
  apply lift_mul (by simpa using lift_parameter_scaled (P i) b 1)
  apply lift_sum
  intro t _
  exact lift_mul (lift_const _) (lift_column r (b+i.val) t)

private theorem digit_row_reflect (a j : ℚ) (r n : ℕ) :
    (∑ t ∈ range (n+1), C ((n.choose t : ℚ)^r) * digitSeries a (a-j) r n t) =
      ∑ t ∈ range (n+1), C ((n.choose t : ℚ)^r) * digitSeries a j r n t := by
  rw [← sum_range_reflect (fun t => C ((n.choose t : ℚ)^r) * digitSeries a (a-j) r n t) (n+1)]
  apply sum_congr rfl
  intro t ht
  have h := mem_range_succ_iff.mp ht
  simp only [Nat.add_sub_cancel,Nat.choose_symm h,digitSeries,Nat.sub_sub_self h,sub_sub_cancel]
  ring

/-- Interchanging the two high-digit column weights fixes the whole row. -/
theorem digitResidual_reflect {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b : ℕ) (a j : ℚ) :
    digitResidual P r b a (a-j) = digitResidual P r b a j := by
  unfold digitResidual
  simp only [digit_row_reflect]

private theorem digit_row_axis (j : ℚ) (r n : ℕ) :
    (∑ t ∈ range (n+1), C ((n.choose t : ℚ)^r) * digitSeries 0 j r n t)
      = rescale (-j) (ordinarySeries r n) := by
  rw [ordinarySeries,rescale_row]
  unfold row digitSeries
  apply sum_congr rfl
  intro t _
  simp only [zero_mul,map_zero,add_zero,one_mul,prod_const_one,zero_sub,
    neg_neg,one_pow,Int.cast_pow,Int.cast_natCast,map_pow,map_natCast,neg_mul]

/-- On the `U=0` axis the residual consists of the existing ordinary
deformation rows evaluated at the scalar variable `−j X`. -/
theorem digitResidual_axis {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b : ℕ) (j : ℚ) :
    digitResidual P r b 0 j =
      ∑ i, C ((P i).eval (b:ℚ)) * rescale (-j) (ordinarySeries r (b+i.val)) := by
  simp only [digitResidual,digit_row_axis,map_zero,zero_mul,add_zero,Polynomial.comp_C,Polynomial.coe_C]

/-- The `V^(2J)` term in the residual is exactly the recurrence applied to
the degree-`2J` companion, with the scale change `V/2`. -/
theorem top_axis_coefficient {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b J : ℕ) :
    coeff (2*J) (digitResidual P r b 0 (1/2)) =
      (∑ i, (P i).eval (b:ℚ) * ordinaryCompanion r J (b+i.val)) / 2^(2*J) := by
  rw [digitResidual_axis,map_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul,coeff_rescale]
  change _ = _ * coeff (2*J) (ordinarySeries r (b+i.val)) / _
  rw [Even.neg_pow ⟨J, by omega⟩,div_pow,one_pow]
  ring

/-- Even centered moments are the only homogeneous terms in a digit
residual. At even degree the extreme coefficient is the companion residual
at the original row divided by the corresponding power of two. -/
theorem digitResidual_homogeneous
    {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b d : ℕ) :
    ∃ q : ℕ → ℚ, (∀ a j : ℚ, coeff d (digitResidual P r b a j) =
      ∑ h ∈ range (d/2+1), q (2*h)*a^(d-2*h)*(2*j-a)^(2*h)) ∧
      (∀ J : ℕ, d = 2*J → q d =
        (∑ i, (P i).eval (b:ℚ) * ordinaryCompanion r J (b+i.val))/2^(2*J)) := by
  obtain ⟨f,hf,he⟩ := digitResidual_lifted P r b d
  obtain ⟨q,hq,H⟩ := binary_even d f hf
  refine ⟨q,fun a j => ?_,fun J hJ => ?_⟩
  · have e1 := he a (2*j-a)
    have e2 := he a (-(2*j-a))
    dsimp only at e1 e2
    rw [show (a+(2*j-a))/2=j by ring] at e1
    rw [show (a+ -(2*j-a))/2=a-j by ring,digitResidual_reflect] at e2
    have hh := H a (2*j-a)
    change (ev a (2*j-a) f + ev a (-(2*j-a)) f)/2 = _ at hh
    rw [e1,e2] at hh
    linarith
  · subst d
    rw [hq]
    have H := he 0 1
    dsimp only at H
    rw [zero_add] at H
    exact H.trans (top_axis_coefficient P r b J)

end
end BinomialPowerSums.OrdinaryDigitExpansion
