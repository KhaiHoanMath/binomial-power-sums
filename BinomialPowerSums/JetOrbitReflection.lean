import BinomialPowerSums.JetOrbitTangent

/-!
# The first derivative of a moving reflection

Reflect x in the hyperplane with normal v + t w where v is perpendicular
to x. Multiplying by the square of the quadratic denominator makes the
formula valid even when the moving normal becomes isotropic.
-/

namespace BinomialPowerSums.JetOrbit

open Polynomial OrthogonalClosure SymplecticVectorOrbit
noncomputable section
set_option maxHeartbeats 700000

variable {K E V : Type} [Field K] [Field E] [Algebra K E] [Algebra ℂ E]
  [AddCommGroup V] [Module ℂ V] (B : LinearMap.BilinForm ℂ V)
  {τ : ℂ → E ≃ₐ[K] E} (f : V →ₗ[ℂ] E) {x v w : V}

theorem reflection_velocity (hv : B v x = 0) (hn : B v v ≠ 0)
    (he : ∀ t, τ t (f x) = f (mirror B (v + t • w) x)) :
    Velocity τ (f x) (algebraMap ℂ E (-(2 * B w x / B v v)) * f v) := by
  let e := algebraMap ℂ E
  let q : E[X] := C (e (B v v)) + X * C (e (B v w + B w v)) + X * X * C (e (B w w))
  have hq (t : ℂ) : q.eval (e t) = e (B (v+t • w) (v+t • w)) := by
    simp only [q,eval_add,eval_C,eval_mul,eval_X,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,map_mul]
    ring
  have h0 : q.eval 0 = e (B v v) := by simpa using hq 0
  have hne : e (B v v) ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hn
  let p := C (f x) * (q*q) - X * C (e (2 * B w x)) * (C (f v) + X * C (f w)) * q
  refine ⟨p,q*q,by rw [eval_mul,h0]; exact mul_ne_zero hne hne,?_,?_,?_⟩
  · simp [p]
  · change _ = e _ * _ * _ + _
    simp only [p,map_sub,derivative_mul,derivative_C,derivative_X,map_add,
      eval_add,eval_mul,eval_sub,eval_one,eval_zero,eval_C,eval_X,h0,map_neg,map_div₀]
    field_simp
    ring
  · intro t
    change p.eval (e t) = τ t (f x) * (q*q).eval (e t)
    rw [he,mirror_apply,map_sub,map_smul,Algebra.smul_def]
    change _ = (f x - e _ * f (v+t • w)) * _
    simp only [p,eval_sub,eval_C,eval_mul,eval_X,eval_add,hq,map_div₀,map_mul]
    by_cases hz : B (v+t • w) (v+t • w) = 0
    · rw [hz]; simp
    have hne' := (map_ne_zero_iff _ e.injective).mpr hz
    have hxt : B (v+t • w) x = t * B w x := by simp [hv]
    rw [hxt,map_mul,map_add f,map_smul f,Algebra.smul_def]
    change _ = (_ - _ * (_ + e t * _)) * _
    field_simp

theorem transvection_velocity (ha : B.IsAlt)
    (he : ∀ t, τ t (f x) = f (transvection B ha v t x)) :
    Velocity τ (f x) (algebraMap ℂ E (B v x) * f v) := by
  refine ⟨C (f x) + X * C (algebraMap ℂ E (B v x) * f v),1,
    by simp,by simp,by simp,fun t => ?_⟩
  rw [he,transvection_apply,map_add f,map_smul f,Algebra.smul_def,map_mul]
  simp [mul_assoc]

end
end BinomialPowerSums.JetOrbit
