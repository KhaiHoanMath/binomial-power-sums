import BinomialPowerSums.SeedRamifiedDescent

/-! # Reduction of a logarithmic frame to its constant residue

Use the inverse of the normalized formal gauge for `−A`. Its equation
places the new coordinate columns in the system with constant matrix
`A(0)`. All changes of coordinates are over the actual Laurent field.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Gauge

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

open PowerSeries FormalNilpotentGauge
variable {e n d : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]
local notation "Mat" => (Matrix (Fin d) (Fin d) ℂ)

private theorem inverse_gauge {R : Type} [Ring R] [Algebra ℂ R] (A : R⟦X⟧)
    (h : IsNilpotent (coeff 0 A)) :
    ∃ H G : R⟦X⟧, G*H = 1 ∧ euler (K := ℂ) H = H*A - C (coeff 0 A)*H := by
  have hn : IsNilpotent (coeff 0 (-A)) := by rw [map_neg]; exact h.neg
  let G := gauge (K := ℂ) (-A) hn
  have hu : IsUnit G := gauge_isUnit _ _
  obtain ⟨H,h1,h2⟩ : ∃ H, G*H = 1 ∧ H*G = 1 := by
    exact ⟨↑hu.unit⁻¹,hu.unit.mul_inv,hu.unit.inv_mul⟩
  refine ⟨H,G,h1,?_⟩
  have he : euler (K := ℂ) G = (-A)*G - G*C (coeff 0 (-A)) := gauge_equation _ _
  have hz : euler (K := ℂ) (G*H) = 0 := by rw [h1,← map_one C,euler_C]
  rw [euler_mul,he,map_neg,map_neg,sub_mul,mul_assoc,h1,mul_one,
    mul_assoc G,neg_mul,mul_neg,sub_neg_eq_add] at hz
  have ht := congrArg (fun t => H*t) hz
  change H * (-A + G * (C (coeff 0 A) * H) + G * euler (K := ℂ) H) = H * 0 at ht
  rw [mul_add,mul_add,mul_neg,← mul_assoc H G,h2,one_mul,← mul_assoc H G,h2,one_mul,
    mul_zero] at ht
  rw [eq_neg_of_add_eq_zero_right ht]
  abel

private def entry (A : Mat⟦X⟧) (i j : Fin d) : ℂ⟦X⟧ :=
  mk fun k => (coeff k A) i j

private theorem entry_mul (A B : Mat⟦X⟧) (i j : Fin d) :
    entry (A*B) i j = ∑ k, entry A i k * entry B k j := by
  ext l
  simp only [entry,coeff_mk,map_sum,coeff_mul,Matrix.sum_apply,Matrix.mul_apply]
  exact Finset.sum_comm

/-- The coordinatewise power-series map into the Laurent field respects
multiplication even though the matrix ring is noncommutative. -/
def intoLaurent : Mat⟦X⟧ →+* Matrix (Fin d) (Fin d) L where
  toFun := matrixSeries
  map_zero' := by
    ext i j : 1
    have h : entry (0 : Mat⟦X⟧) i j = 0 := by ext; simp [entry]
    change emb _ = 0
    exact (congrArg emb h).trans (map_zero emb)
  map_one' := by
    ext i j : 1
    have h : entry (1 : Mat⟦X⟧) i j = if i = j then 1 else 0 := by
      ext k
      simp only [entry,coeff_mk,coeff_one]
      split_ifs <;> simp_all [Matrix.one_apply]
    change emb (entry 1 i j) = _
    rw [h,Matrix.one_apply]
    split <;> simp
  map_add' A B := by
    ext i j : 1
    have h : entry (A+B) i j = entry A i j + entry B i j := by ext; simp [entry]
    change emb (entry (A+B) i j) = emb (entry A i j) + emb (entry B i j)
    rw [h,map_add]
  map_mul' A B := by
    ext i j : 1
    change emb (entry (A*B) i j) = _
    rw [entry_mul,map_sum,Matrix.mul_apply]
    simp only [map_mul]
    rfl

private theorem euler_entry (A : Mat⟦X⟧) (i j : Fin d) :
    x * (intoLaurent A i j)′ = intoLaurent (euler (K := ℂ) A) i j := by
  ext m
  rw [euler_coeff]
  change (m : ℂ) * (entry A i j : L).coeff m =
    (entry (euler (K := ℂ) A) i j : L).coeff m
  rw [PowerSeries.coeff_coe,PowerSeries.coeff_coe]
  split
  · exact mul_zero _
  · rename_i hm
    simp only [entry,coeff_mk,coeff_euler,Matrix.smul_apply,smul_eq_mul]
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (by omega : 0 ≤ m)]

theorem euler_product (A : Mat⟦X⟧) (w : Fin d → L) (i : Fin d) :
    x * ((intoLaurent A).mulVec w i)′ =
      (intoLaurent (euler (K := ℂ) A)).mulVec w i +
        (intoLaurent A).mulVec (fun j => x * (w j)′) i := by
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row,map_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,← euler_entry]
  ring

/-- Change a regular Euler matrix to its constant residue over the original
ramified Laurent field. -/
theorem normalize (F : Frame he n d V) {D : Connection QK V} {A : Mat⟦X⟧}
    (h : F.IsLogarithmic D A) (hn : IsNilpotent (coeff 0 A)) :
    ∃ F' : Frame he n d V, F'.IsLogarithmic D (C (coeff 0 A)) := by
  obtain ⟨H,G,hg,hH⟩ := inverse_gauge A hn
  let F' : Frame he n d V := {
    basis := F.basis
    matrix := intoLaurent H * F.matrix
    inverse := F.inverse * intoLaurent G
    left := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (intoLaurent G),← map_mul,hg,map_one,
        Matrix.one_mul,F.left] }
  have hw (v) : F'.coord v = (intoLaurent H).mulVec (F.coord v) := by
    rw [show F'.coord v = (intoLaurent H * F.matrix).mulVec
      (fun i => pull he (baseMap (F.basis.repr v i))) from rfl,← Matrix.mulVec_mulVec]
    rfl
  refine ⟨F',?_⟩
  intro v i
  have ha : (e : L) • F.coord (z • D.deriv v) =
      (fun j => x * (F.coord v j)′) + (intoLaurent A).mulVec (F.coord v) := funext (h v)
  rw [hw,hw,euler_product,hH,map_sub,map_mul,map_mul,Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Pi.sub_apply]
  change ((e : L) • (intoLaurent H).mulVec (F.coord (z • D.deriv v))) i = _
  rw [← Matrix.mulVec_smul,ha,Matrix.mulVec_add,Pi.add_apply]
  change _ = _ - (intoLaurent (C (coeff 0 A))).mulVec ((intoLaurent H).mulVec (F.coord v)) i +
    _ + (intoLaurent (C (coeff 0 A))).mulVec ((intoLaurent H).mulVec (F.coord v)) i
  abel

end
end BinomialPowerSums.GeometricObstruction.Ramified.Gauge
