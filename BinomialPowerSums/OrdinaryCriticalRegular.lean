import BinomialPowerSums.OrdinaryCriticalLattice

/-!
# Clearing a meromorphic fundamental matrix

If all solutions are meromorphic at z, some (X−z)^m times the seed
admits a polynomial annihilator regular at z, possibly of high order.
Clear the poles of the fundamental matrix. The resulting scalar row
and all its derivatives are Taylor series. The inverse matrix then
bounds the poles of the rational coordinates of all these derivatives.
-/

namespace BinomialPowerSums.SeedGalois.Critical

open Polynomial PrimeJet Finset ComplexSeed PeriodSubquotient DifferentialMatrix
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 6500

local instance ocRegularDiffL : Differential L := ⟨CompanionJets.laurentD⟩

variable {n : ℕ} {z : ℂ}

private theorem invert (Y : (Matrix (Fin n) (Fin n) L)ˣ) (b : L)
    (hb : ∀ i j, b * (Y⁻¹).val i j ∈ Taylor) (v : Fin n → L)
    (h : ∀ j, (Matrix.vecMul v Y.val) j ∈ Taylor) :
    ∀ i, b * v i ∈ Taylor := by
  intro i
  have he : Matrix.vecMul (Matrix.vecMul v Y.val) (Y⁻¹).val = v := by
    rw [Matrix.vecMul_vecMul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.vecMul_one]
  rw [← congrFun he i]
  change b * (∑ j, Matrix.vecMul v Y.val j * (Y⁻¹).val j i) ∈ Taylor
  rw [mul_sum]
  refine Taylor.sum_mem fun j _ => ?_
  rw [mul_left_comm]
  exact Taylor.mul_mem (h j) (hb j i)

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
    (B : Frame n E)

def multiplier (z : ℂ) : K := algebraMap ℂ[X] K (X-C z)

theorem multiplier_ne (z : ℂ) : multiplier z ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] K)).mpr (X_sub_C_ne_zero _)

theorem multiplier_local (z : ℂ) :
    ∃ u : ℂ⟦X⟧, place z (multiplier z) = emb u * emb PowerSeries.X := by
  refine ⟨1,?_⟩
  rw [multiplier,place_poly,map_one,one_mul]
  simp [Polynomial.taylor_apply]

theorem split_relation (hz : SplitSystem (B.system.map (place z))) (a : Fin n → K) :
    ∃ (m d : ℕ) (p : Fin (d+1) → ℂ[X]), (p (Fin.last d)).eval z ≠ 0 ∧
      ∑ i,algebraMap ℂ[X] K (p i) • B.D.deriv^[i.val] ((multiplier z)^m • a) = 0 := by
  obtain ⟨Y,hY⟩ := hz
  let _ : Algebra K L := (place z).toAlgebra
  have : DifferentialAlgebra K L := ⟨place_deriv z⟩
  let φ (j : Fin n) := columnValue Y.val j
  have hh (j) : B.D.IsSolution (φ j) := columnValue_horizontal B Y.val hY j
  obtain ⟨m,hm⟩ := clear_family _ (multiplier_local z) (fun j => φ j a)
  obtain ⟨k,hk⟩ := clear_family _ (multiplier_local z) (fun i : Fin n × Fin n => (Y⁻¹).val i.1 i.2)
  let v (i : ℕ) := B.D.deriv^[i] ((multiplier z)^m • a)
  have hv (i j) : φ j (v i) ∈ Taylor := by
    induction i with
    | zero =>
      unfold v
      rw [Function.iterate_zero_apply,map_smul,Algebra.smul_def]
      exact hm j
    | succ i ih =>
      change φ j (B.D.deriv^[i+1] _) ∈ Taylor
      rw [Function.iterate_succ_apply',← hh]
      obtain ⟨f,hf⟩ := ih
      exact ⟨PowerSeries.derivative ℂ f,(deriv_emb f).symm.trans (congrArg Differential.deriv hf)⟩
  refine ⟨m,polynomial_relation v ((multiplier z)^k) (pow_ne_zero _ (multiplier_ne z)) ?_⟩
  intro j i
  rw [map_mul]
  refine invert Y _ (fun i j => hk (i,j)) (fun i => place z (v j i)) ?_ i
  intro l
  change (∑ i, place z (v j i) * Y.val i l) ∈ Taylor
  have hs : ∑ i, place z (v j i) * Y.val i l = φ l (v j) := by
    change _ = ∑ i,v j i • Y.val i l
    simp only [Algebra.smul_def]
    rfl
  rw [hs]
  exact hv j l

theorem split_regular {u : ℕ → ℂ} (hm : Least u n)
    (hB : B.D = connection hm) (hz : SplitSystem (B.system.map (place z))) :
    ∃ (m d : ℕ) (p : Fin (d+1) → ℂ[X]), (p (Fin.last d)).eval z ≠ 0 ∧
      ∑ i,(p i : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[i.val]
        (((X-C z : ℂ[X]) : ℂ⟦X⟧)^m * PowerSeries.mk u) = 0 := by
  obtain ⟨m,d,p,hp,he⟩ := split_relation B hz (seedCoordinates u hm 0)
  let f : ℂ⟦X⟧ := ((X-C z : ℂ[X]) : ℂ⟦X⟧)^m * PowerSeries.mk u
  let v := multiplier z ^ m • seedCoordinates u hm 0
  let ψ : (Fin n → K) →ₗ[K] L := (spanJets u n).subtype.comp (SeedGalois.coordinates hm).toLinearMap
  have hd (i : ℕ) :
      ψ (B.D.deriv^[i] v) = emb ((PowerSeries.derivative ℂ)^[i] f) := by
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply,Function.iterate_zero_apply]
      unfold v f
      rw [map_smul]
      change _ • (SeedGalois.coordinates hm (seedCoordinates u hm 0)).val = _
      rw [seedCoordinates_val, Algebra.smul_def,multiplier,map_pow,map_mul,map_pow]
      change (((X-C z : ℂ[X]) : K) : L)^m * _ = _
      rw [← RatFunc.coe_coe]
      rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',← deriv_emb, ← ih]
      change (SeedGalois.coordinates hm (B.D.deriv _)).val =
        ambient.deriv (SeedGalois.coordinates hm _).val
      rw [hB,coords_derivative]
      rfl
  refine ⟨m,d,p,hp,emb_injective ?_⟩
  rw [map_sum,map_zero]
  have hx := congrArg ψ he
  simp only [map_sum,map_smul,map_zero] at hx
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hx
  change emb _ = algebraMap ℂ[X] K (p i) • ψ (B.D.deriv^[i.val] v)
  rw [map_mul,hd,Algebra.smul_def]
  change _ = ((p i : K) : L) * _
  rw [← RatFunc.coe_coe]
  rfl

end
end BinomialPowerSums.SeedGalois.Critical
