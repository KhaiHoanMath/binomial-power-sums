import BinomialPowerSums.SeedRamifiedGauge
import BinomialPowerSums.SeedRamifiedPolynomial

/-! # Further ramification preserves the index bound

Pull back a normalized logarithmic frame by `t = s^m`. The constant
matrix becomes `m N`, so any power annihilating the former residue
still annihilates the new one.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Ascent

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

variable {e m n d b : ℕ} {he : 0 < e} {hm : 0 < m}
  {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V}

theorem pull_pull (hm : 0 < m) (he : 0 < e) (a : L) :
    pull hm (pull he a) = pull (Nat.mul_pos hm he) a := by
  ext k
  by_cases hk : (m : ℤ) ∣ k
  · obtain ⟨j,rfl⟩ := hk
    rw [pull_coeff]
    by_cases hj : (e : ℤ) ∣ j
    · obtain ⟨l,rfl⟩ := hj
      rw [pull_coeff,← mul_assoc,← Nat.cast_mul,pull_coeff]
    · rw [pull_coeff_off he _ _ hj,pull_coeff_off]
      rw [Nat.cast_mul]
      rintro ⟨l,hl⟩
      rw [mul_assoc] at hl
      exact hj ⟨l,mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) hl⟩
  · rw [pull_coeff_off hm _ _ hk,pull_coeff_off]
    rw [Nat.cast_mul]
    exact fun h => hk (dvd_trans (dvd_mul_right _ _) h)

theorem pull_constant (hm : 0 < m) (a : ℂ) :
    pull hm (algebraMap ℂ L a) = algebraMap ℂ L a := by
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.embDomainRingHom_C

def liftFrame (hm : 0 < m) (F : Frame he n d V) : Frame (Nat.mul_pos hm he) n d V where
  basis := F.basis
  matrix := F.matrix.map (pull hm)
  inverse := F.inverse.map (pull hm)
  left := by rw [← Matrix.map_mul,F.left,Matrix.map_one _ (map_zero _) (map_one _)]

theorem liftFrame_coord (hm : 0 < m) (F : Frame he n d V) (v : V) :
    (liftFrame hm F).coord v = pull hm ∘ F.coord v := by
  funext i
  change (F.matrix.map (pull hm)).mulVec (fun j => pull (Nat.mul_pos hm he)
    (baseMap (F.basis.repr v j))) i = pull hm (F.matrix.mulVec
      (fun j => pull he (baseMap (F.basis.repr v j))) i)
  rw [RingHom.map_mulVec]
  simp only [Function.comp_def,pull_pull]

private theorem residue_scale (hm : 0 < m) (N : Matrix (Fin d) (Fin d) ℂ) :
    matrixSeries (PowerSeries.C ((m : ℂ) • N)) =
      (m : L) • (matrixSeries (PowerSeries.C N)).map (pull hm) := by
  ext i j : 1
  rw [Matrix.smul_apply,Matrix.map_apply,series_C_entry,series_C_entry,pull_constant,
    Matrix.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_natCast]

theorem liftFrame_logarithmic (hm : 0 < m) {F : Frame he n d V} {N : Matrix (Fin d) (Fin d) ℂ}
    (h : F.IsLogarithmic D (PowerSeries.C N)) :
    (liftFrame hm F).IsLogarithmic D (PowerSeries.C ((m : ℂ) • N)) := by
  intro v i
  rw [liftFrame_coord,liftFrame_coord,Function.comp_apply,Function.comp_apply,
    Nat.cast_mul,mul_assoc,← map_natCast (pull hm) e,← map_mul,h,map_add,mul_add,
    pull_euler,residue_scale,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,RingHom.map_mulVec]

/-- The ramification index may be multiplied by any positive integer. -/
theorem multiply (hm : 0 < m) (h : HasFrameAt he D b) : HasFrameAt (Nat.mul_pos hm he) D b := by
  obtain ⟨n,d,F,A,h,hn⟩ := h
  obtain ⟨F',h'⟩ := Gauge.normalize F h ⟨b,hn⟩
  refine ⟨n,d,liftFrame hm F',_,liftFrame_logarithmic hm h',?_⟩
  rw [PowerSeries.coeff_C,if_pos rfl,smul_pow,hn,smul_zero]

end
end BinomialPowerSums.GeometricObstruction.Ramified.Ascent
