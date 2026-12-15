import BinomialPowerSums.OrthogonalSpecialization
import BinomialPowerSums.OrthogonalMirror

/-!
# Specializing a family of reflection matrices

A polynomial curve of vectors yields rational matrix entries for
the reflections. Multiplication by the square of the quadratic norm
clears all denominators, including at null vectors.
-/

namespace BinomialPowerSums.OrthogonalClosure

open Polynomial Specialization
noncomputable section
set_option maxHeartbeats 500000

variable {ι : Type} {e : ι → ℂ} {F : Type} [Field F] [Algebra ℂ F]

def Regular (e : ι → ℂ) (u : ι → F) : Prop :=
  ∃ p : F[X], ∀ i, p.eval (algebraMap ℂ F (e i)) = u i

theorem regular_const (a : F) : Regular e (fun _ => a) := ⟨C a,fun _ => eval_C⟩

theorem Regular.mul {u v : ι → F} (hu : Regular e u) (hv : Regular e v) :
    Regular e (fun i => u i * v i) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  exact ⟨p*q,fun _ => by rw [eval_mul,hp,hq]⟩

theorem regular_sum {J : Type} [Fintype J] (u : J → ι → F)
    (hu : ∀ j, Regular e (u j)) : Regular e (fun i => ∑ j, u j i) := by
  choose p hp using hu
  exact ⟨∑ j,p j,fun i => by simp only [eval_finsetSum,hp]⟩

variable {n : ℕ} {w : ι → Fin n → ℂ}
def Curve (e : ι → ℂ) (w : ι → Fin n → ℂ) : Prop :=
  ∀ f : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∃ p : ℂ[X], ∀ i, p.eval (e i) = f (w i)

theorem Curve.linear (hc : Curve e w) (f : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    Regular e (fun i => algebraMap ℂ F (f (w i))) := by
  obtain ⟨p,hp⟩ := hc f
  exact ⟨p.map (algebraMap ℂ F),fun i => by rw [eval_map,eval₂_at_apply,hp]⟩

variable (B : LinearMap.BilinForm ℂ (Fin n → ℂ))

theorem Curve.square (hc : Curve e w) :
    Regular e (fun i => algebraMap ℂ F (B (w i) (w i))) := by
  have he (i : ι) : B (w i) (w i) =
      ∑ j, w i j * B (w i) (Pi.single j 1) := by
    conv_lhs => arg 2; rw [← Finset.univ_sum_single (w i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul,← map_smul,← Pi.single_smul',smul_eq_mul,mul_one]
  simp_rw [he,map_sum,map_mul]
  exact regular_sum (fun j i => algebraMap ℂ F (w i j) *
    algebraMap ℂ F (B (w i) (Pi.single j 1)))
      (fun j => (hc.linear (LinearMap.proj j)).mul (hc.linear (B.flip (Pi.single j 1))))

theorem Curve.scalar (hc : Curve e w) (f : (Fin n → ℂ) →ₗ[ℂ] F) :
    Regular e (fun i => f (w i)) := by
  have he (i : ι) : f (w i) =
      ∑ j, algebraMap ℂ F (w i j) * f (Pi.single j 1) := by
    conv_lhs => rw [← Finset.univ_sum_single (w i),map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Algebra.smul_def,← map_smul,← Pi.single_smul',smul_eq_mul,mul_one]
  simp_rw [he]
  exact regular_sum _ (fun j => (hc.linear (LinearMap.proj j)).mul (regular_const _))

theorem Curve.special {K : Type} [Field K] [Algebra K F] (hc : Curve e w)
    (f : (Fin n → ℂ) →ₗ[ℂ] F) (I : Set ι) (σ : I → F ≃ₐ[K] F)
    (a : ι) (ha : B (w a) (w a) ≠ 0) (x : Fin n → ℂ)
    (h : ∀ i : I, f (mirror B (w i.val) x) = σ i (f x)) :
    Special (fun i : I => algebraMap ℂ F (e i.val)) σ (algebraMap ℂ F (e a))
      (f x) (f (mirror B (w a) x)) := by
  obtain ⟨q,hq⟩ := hc.square (F := F) B
  obtain ⟨p,hp⟩ := hc.linear (F := F) (B.flip x)
  obtain ⟨r,hr⟩ := hc.scalar f
  let P := (C (f x) * q - 2 * p * r) * q
  have he (i : ι) : P.eval (algebraMap ℂ F (e i)) =
      f (mirror B (w i) x) * (q^2).eval (algebraMap ℂ F (e i)) := by
    rw [mirror_apply,map_sub,map_smul,Algebra.smul_def,map_div₀,map_mul,map_ofNat]
    simp only [P,eval_mul,eval_sub,eval_C,eval_ofNat,eval_pow,hq,hp,hr]
    rw [show B.flip x (w i) = B (w i) x from rfl]
    by_cases hi : B (w i) (w i) = 0
    · simp [hi]
    have hn := (map_ne_zero_iff _ (algebraMap ℂ F).injective).mpr hi
    field_simp
  refine ⟨P,q^2,?_,he a,fun i => (he i.val).trans (by rw [h i])⟩
  rw [eval_pow,hq]
  exact pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap ℂ F).injective).mpr ha)

end
end BinomialPowerSums.OrthogonalClosure
