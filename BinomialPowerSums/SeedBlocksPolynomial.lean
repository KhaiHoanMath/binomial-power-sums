import BinomialPowerSums.SeedBlocksFinite
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Algebraicity of the finite orbit

The product over the orbit is invariant. In particular the orbit
polynomial descends, as does each product of derivatives. One rational
polynomial multiplier makes all the conjugates integral.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex (K)
open Polynomial
open scoped RatFunc Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 5000

variable {E : Type} [Field E] [Algebra K E] [Differential E]
local notation "ι" => algebraMap K E
local notation "π" => algebraMap ℂ[X] K

def FiniteOrbit (x : E) (s : Finset E) : Prop :=
  ∀ y, y ∈ s ↔ ∃ σ : automorphisms E, σ.val x = y

variable {x : E} {s : Finset E}

theorem FiniteOrbit.self (hs : FiniteOrbit x s) : x ∈ s :=
  (hs _).mpr ⟨1,rfl⟩

theorem FiniteOrbit.product (hs : FiniteOrbit x s) (σ : automorphisms E)
    {A : Type} [CommMonoid A] (f : E → A) :
    ∏ y ∈ s, f (σ.val y) = ∏ y ∈ s, f y := by
  refine Finset.prod_bij (fun y _ => σ.val y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨τ,rfl⟩ := (hs y).mp hy
    exact (hs _).mpr ⟨σ*τ,rfl⟩
  · exact fun _ _ _ _ he => σ.val.injective he
  · intro y hy
    obtain ⟨τ,rfl⟩ := (hs y).mp hy
    exact ⟨σ.val.symm (τ.val x),(hs _).mpr ⟨σ⁻¹*τ,rfl⟩,σ.val.apply_symm_apply _⟩

def FixedBase (E : Type) [Field E] [Algebra K E] [Differential E] : Prop :=
  ∀ x : E, (∀ σ : automorphisms E, σ.val x = x) → ∃ a : K, algebraMap K E a = x

theorem FiniteOrbit.algebraic (hs : FiniteOrbit x s) (hf : FixedBase E) {y : E}
    (hy : y ∈ s) : IsAlgebraic K y := by
  let p : E[X] := ∏ y ∈ s, (X-C y)
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => X_sub_C_ne_zero a)
  have hfix (σ : automorphisms E) : p.map σ.val.toRingHom = p := by
    simp only [p,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
    exact hs.product σ (fun a => X-C a)
  have hcoeff : p ∈ Polynomial.lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro n
    apply hf
    intro σ
    change σ.val.toRingHom _ = _
    rw [← coeff_map,hfix]
  obtain ⟨q,hq⟩ := (mem_lifts _).mp hcoeff
  refine ⟨q,fun h => hp (hq.symm.trans (by rw [h,Polynomial.map_zero])),?_⟩
  rw [aeval_def,eval₂_eq_eval_map,hq,show p = ∏ y ∈ s, (X-C y) from rfl,eval_prod]
  exact Finset.prod_eq_zero hy (by simp)

theorem FiniteOrbit.derivatives (hs : FiniteOrbit x s) (hf : FixedBase E) (k : ℕ) :
    ∃ a : K, ι a = ∏ y ∈ s, Differential.deriv^[k] y := by
  apply hf
  intro σ
  have he (y : E) : σ.val (Differential.deriv^[k] y) = Differential.deriv^[k] (σ.val y) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',← σ.prop,ih,Function.iterate_succ_apply']
  rw [map_prod]
  simp_rw [he]
  exact hs.product σ _

theorem FiniteOrbit.scale (hs : FiniteOrbit x s) (a : K) :
    ∃ t : Finset E, FiniteOrbit (ι a*x) t ∧ ∀ z ∈ t, ∃ y ∈ s, ι a * y = z := by
  classical
  refine ⟨s.image (fun y => ι a * y),?_,fun z hz => Finset.mem_image.mp hz⟩
  intro z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨σ,rfl⟩ := (hs _).mp hy
    exact ⟨σ,by rw [map_mul,σ.val.commutes]⟩
  rintro ⟨σ,rfl⟩
  exact ⟨_,(hs _).mpr ⟨σ,rfl⟩,by rw [map_mul,σ.val.commutes]⟩

section Integral
variable [Algebra ℂ[X] E] [IsScalarTower ℂ[X] K E]

omit [Differential E] in
theorem integral_scale (h : IsAlgebraic K x) :
    ∃ p : ℂ[X], p ≠ 0 ∧ IsIntegral ℂ[X] (ι (π p) * x) := by
  have ha : IsAlgebraic ℂ[X] x :=
    (IsFractionRing.isAlgebraic_iff ℂ[X] K E).mpr h
  obtain ⟨p,hp,hi⟩ := ha.exists_integral_multiple
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℂ[X] K E] at hi
  exact ⟨p,hp,hi⟩

theorem FiniteOrbit.integral (hs : FiniteOrbit x s) (h : IsIntegral ℂ[X] x) :
    ∀ y ∈ s, IsIntegral ℂ[X] y := by
  intro y hy
  obtain ⟨σ,rfl⟩ := (hs _).mp hy
  exact h.map (σ.val.toAlgHom.restrictScalars ℂ[X])

end Integral

end
end BinomialPowerSums.SeedGalois
