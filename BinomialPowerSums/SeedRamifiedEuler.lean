import BinomialPowerSums.SeedRamifiedFrame

/-! # The Euler connection on each graded piece of a ramified lattice

In a frame with regular connection matrix `A(t)` for `t∂ₜ`, the action
of `e z∂_z` on the `k`th graded piece is `k I + A(0)`. Hence the
factor `(z∂_z − k/e)^b` raises the filtration whenever `A(0)^b = 0`.
The coordinate equation can be checked just on a rational basis.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {e n d : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]

/-- Interpret a power series of matrices as a matrix of Laurent series. -/
def matrixSeries (A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) L :=
  Matrix.of fun i j => emb (PowerSeries.mk fun k => (PowerSeries.coeff k A) i j)

namespace Frame

variable {F : Frame he n d V} {D : Connection QK V}
  {A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)}

/-- Connection matrix in the pulled-back coordinates, for `t∂ₜ`. -/
def IsLogarithmic (F : Frame he n d V) (D : Connection QK V)
    (A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  ∀ (v : V) (i : Fin d),
    (e : L) * F.coord (z • D.deriv v) i =
      x * (F.coord v i)′ + (matrixSeries A).mulVec (F.coord v) i

theorem isLogarithmic_of_basis
    (h : ∀ j i, (e : L) * F.coord (z • D.deriv (F.basis j)) i =
      x * (F.coord (F.basis j) i)′ + (matrixSeries A).mulVec (F.coord (F.basis j)) i) :
    F.IsLogarithmic D A := by
  have aux (c : QK) (j : Fin n) (i : Fin d) :
      (e : L) * F.coord (z • D.deriv (c • F.basis j)) i =
        x * (F.coord (c • F.basis j) i)′ +
          (matrixSeries A).mulVec (F.coord (c • F.basis j)) i := by
    rw [D.leibniz,smul_add,smul_smul,smul_comm z c,map_add,Pi.add_apply,
      coord_smul,coord_smul F c,coord_smul F c,Matrix.mulVec_smul]
    simp only [Pi.smul_apply,smul_eq_mul,Derivation.leibniz]
    linear_combination
      pull he (baseMap c) * h j i - F.coord (F.basis j) i * pull_base_euler he c
  intro v i
  rw [← F.basis.sum_repr v]
  simp only [map_sum,Finset.smul_sum,Finset.mul_sum,Finset.sum_apply,Matrix.mulVec_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => aux _ j i

/-- Laurent coefficient of a pulled-back vector in the logarithmic frame. -/
def term (F : Frame he n d V) (v : V) (k : ℤ) (i : Fin d) : ℂ :=
  (F.coord v i).coeff k

private theorem coeff_matrixSeries {k : ℤ} {v : V} (hv : v ∈ F.step k) (i : Fin d) :
    ((matrixSeries A).mulVec (F.coord v) i).coeff k =
      (PowerSeries.coeff 0 A).mulVec (F.term v k) i := by
  rw [Matrix.mulVec_apply,dotProduct,HahnSeries.coeff_sum,Matrix.mulVec_apply,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  let p : ℂ⟦X⟧ := PowerSeries.mk fun m => (PowerSeries.coeff m A) i j
  change (emb p * F.coord v j).coeff k = (PowerSeries.coeff 0 A) i j * (F.coord v j).coeff k
  simpa only [zero_add,powerSeries_coeff_zero,p,PowerSeries.coeff_mk] using
    (powerSeries_above p).mul_coeff (hv j)

theorem IsLogarithmic.graded (h : F.IsLogarithmic D A) (a : ℚ) {k : ℤ} {v : V}
    (hv : v ∈ F.step k) (i : Fin d) :
    (e : ℂ) * F.term (shift D a v) k i =
      ((k : ℂ) - (e : ℂ)*a) * F.term v k i +
      (PowerSeries.coeff 0 A).mulVec (F.term v k) i := by
  have hi := congrArg (fun u : L => u.coeff k) (h v i)
  simp only [nat_mul_coeff,HahnSeries.coeff_add,euler_coeff,coeff_matrixSeries hv] at hi
  rw [term,shift,map_sub,Pi.sub_apply,coord_smul F (a : QK),Pi.smul_apply,smul_eq_mul,
    map_ratCast,map_ratCast,HahnSeries.coeff_sub,rat_mul_coeff,term]
  linear_combination hi

theorem IsLogarithmic.shift_mem (h : F.IsLogarithmic D A) (a : ℚ) {k : ℤ} {v : V}
    (hv : v ∈ F.step k) : shift D a v ∈ F.step k := by
  intro i m hm
  have hv' : v ∈ F.step m := fun j l hl => hv j l (hl.trans hm)
  have hz : F.term v m = 0 := funext fun j => hv j m hm
  have hi := h.graded a hv' i
  rw [hz,Pi.zero_apply,mul_zero,Matrix.mulVec_zero,Pi.zero_apply,add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast he.ne')

theorem IsLogarithmic.repeat_shift (h : F.IsLogarithmic D A) (b : ℕ)
    {k : ℤ} {v : V} (hv : v ∈ F.step k) :
    let u := factors D (List.replicate b ((k : ℚ)/e)) v
    u ∈ F.step k ∧
      ((e : ℂ)^b) • F.term u k = ((PowerSeries.coeff 0 A)^b).mulVec (F.term v k) := by
  induction b with
  | zero =>
    simp only [List.replicate_zero,pow_zero,one_smul,Matrix.one_mulVec]
    exact ⟨hv,rfl⟩
  | succ b ih =>
    simp only [List.replicate_succ,factors_cons]
    refine ⟨h.shift_mem _ ih.1,?_⟩
    rw [pow_succ',pow_succ' (PowerSeries.coeff 0 A),← Matrix.mulVec_mulVec,
      ← ih.2,Matrix.mulVec_smul]
    ext i
    have hi := h.graded ((k : ℚ)/e) ih.1 i
    have hz : (k : ℂ) - e * (((k : ℚ)/e : ℚ) : ℂ) = 0 := by
      rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
        mul_div_cancel₀ _ (by exact_mod_cast he.ne' : (e : ℂ) ≠ 0),sub_self]
    rw [hz,zero_mul,zero_add] at hi
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_comm (e : ℂ),mul_assoc,hi]

/-- Nilpotence on the residue acts as a one-step improvement of Laurent order. -/
theorem IsLogarithmic.raise (h : F.IsLogarithmic D A) {b : ℕ}
    (hn : (PowerSeries.coeff 0 A)^b = 0) {k : ℤ} {v : V} (hv : v ∈ F.step k) :
    factors D (List.replicate b ((k : ℚ)/e)) v ∈ F.step (k+1) := by
  obtain ⟨hu,hc⟩ := h.repeat_shift b hv
  rw [hn,Matrix.zero_mulVec] at hc
  have hz := (smul_eq_zero.mp hc).resolve_left
    (pow_ne_zero b (by exact_mod_cast he.ne' : (e : ℂ) ≠ 0))
  intro i m hm
  rcases (show m ≤ k by omega).eq_or_lt with rfl|hl
  · exact congrFun hz i
  · exact hu i m hl

end Frame

end
end BinomialPowerSums.GeometricObstruction.Ramified
