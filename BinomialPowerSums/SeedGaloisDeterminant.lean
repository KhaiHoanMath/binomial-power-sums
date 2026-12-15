import BinomialPowerSums.SeedGaloisConnection
import BinomialPowerSums.SeedGaloisAction

/-!
# Determinants in a solution representation

The representation acts on a fundamental matrix by right multiplication.
If a nonzero rational multiple of the Wronskian is constant, the image
therefore lies in the special linear group. In rank two a self-adjoint
equation supplies exactly this rational multiple.
-/

namespace BinomialPowerSums.SeedGalois.Frame

open PeriodSubquotient DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open FifthComplex (K)

variable {n : ℕ} {F : Type} [Field F] [Algebra K F] [Algebra ℂ F]
    [Differential F] [IsScalarTower ℂ K F] (B : Frame n F)

omit [IsScalarTower ℂ K F] in
theorem matrix_action (σ : automorphisms F) :
    B.matrix.map σ.val = B.matrix * (B.actionMatrix σ).map (algebraMap ℂ F) := by
  ext i j
  change σ.val (B.u j (Pi.single i 1)) = _
  rw [B.action_formula,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [IsScalarTower ℂ K F] in
theorem determinant_action (σ : automorphisms F) :
    σ.val B.matrix.det = B.matrix.det * algebraMap ℂ F (B.actionMatrix σ).det := by
  have h := congrArg Matrix.det (B.matrix_action σ)
  rw [Matrix.det_mul] at h
  exact (σ.val.toAlgHom.map_det B.matrix).trans
    (h.trans (congrArg (B.matrix.det * ·) ((algebraMap ℂ F).map_det _).symm))

theorem determinant_one_of_rational (a : K) (ha : a ≠ 0)
    (h : (algebraMap K F a * B.matrix.det)′ = 0) (σ : automorphisms F) :
    (B.actionMatrix σ).det = 1 := by
  obtain ⟨c,hc⟩ := (B.constants _).mp h
  have hfix := congrArg σ.val hc
  rw [automorphism_constant,← hc,map_mul,σ.val.commutes,B.determinant_action] at hfix
  have hn := (map_ne_zero_iff _ (algebraMap K F).injective).mpr ha
  have hd : B.matrix.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp B.matrix_isUnit)
  apply (algebraMap ℂ F).injective
  rw [map_one]
  exact mul_left_cancel₀ hd ((mul_left_cancel₀ hn hfix).trans (mul_one _).symm)

end
end BinomialPowerSums.SeedGalois.Frame

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {u : ℕ → ℂ} (hm : Least u 2)


private def e (i : Fin 2) : Fin 2 → K := Pi.single i 1

private theorem coords_e (i : Fin 2) :
    (coordinates hm (e i)).val = jet u i.val := by
  rw [coords_value]
  rw [Finset.sum_eq_single i]
  · rw [e,Pi.single_eq_same,one_smul]
  · intro j _ h
    rw [e,Pi.single_eq_of_ne h,Algebra.smul_def,map_zero,zero_mul]
  · simp

private theorem step_zero : (connection hm).deriv (e 0) = e 1 := by
  apply (coordinates hm).injective
  rw [coords_derivative]
  apply Subtype.ext
  change ambient.deriv (coordinates hm (e 0)).val = _
  rw [coords_e,coords_e]
  exact deriv_jet _ _

private theorem step_one (a b : K)
    (he : a • jet u 2 + a′ • jet u 1 = b • jet u 0) :
    (connection hm).deriv (a • e 1) = b • e 0 := by
  apply (coordinates hm).injective
  rw [coords_derivative,map_smul (coordinates hm),map_smul (coordinates hm),Connection.leibniz]
  apply Subtype.ext
  change a′ • (coordinates hm (e 1)).val + a • ambient.deriv (coordinates hm (e 1)).val =
    b • (coordinates hm (e 0)).val
  rw [coords_e,coords_e,deriv_jet,add_comm]
  exact he

variable {F : Type} [Field F] [Algebra K F] [Algebra ℂ F]
    [Differential F] [IsScalarTower ℂ K F] (B : Frame 2 F)

theorem self_adjoint_det (hD : B.D = connection hm)
    (h : ∃ a b : K, a ≠ 0 ∧ a • jet u 2 + a′ • jet u 1 = b • jet u 0)
    (σ : automorphisms F) : (B.actionMatrix σ).det = 1 := by
  obtain ⟨a,b,ha,he⟩ := h
  apply B.determinant_one_of_rational a ha _ σ
  have hw : algebraMap K F a * B.matrix.det =
      B.u 0 (e 0) * B.u 1 (a • e 1) - B.u 1 (e 0) * B.u 0 (a • e 1) := by
    rw [Matrix.det_fin_two,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]
    unfold Frame.matrix e
    ring
  rw [hw,map_sub,Derivation.leibniz,Derivation.leibniz]
  rw [B.horizontal 0 _,B.horizontal 1 _,B.horizontal 1 _,B.horizontal 0 _,
    hD,step_zero,step_one hm a b he]
  simp only [smul_eq_mul,map_smul]
  simp only [Algebra.smul_def]
  ring

end
end BinomialPowerSums.SeedGalois
