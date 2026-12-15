import BinomialPowerSums.SeedBlocksPolynomial
import BinomialPowerSums.SeedBlocksTaylor

/-!
# Regularity of integral elements with a Laurent realization

The translated coordinate embeds the polynomial ring into the power
series ring. Thus an integral element whose image lies in the Laurent
field has Taylor expansion, as do all of its successive derivatives.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex (K L)
open PrimeJet Polynomial
open scoped Differential RatFunc LaurentSeries PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 4000

local notation "π" => algebraMap ℂ[X] K
local instance sbProductsDiffL : Differential L := ⟨CompanionJets.laurentD⟩

private def translate (c : ℂ) : ℂ[X] →+* ℂ⟦X⟧ :=
  (Polynomial.coeToPowerSeries.ringHom (R := ℂ)).comp (Polynomial.taylorEquiv c).toRingHom

theorem place_zero (a : K) : place 0 a = algebraMap K L a := by
  induction a using RatFunc.induction_on with
  | f p q _ =>
    rw [map_div₀,map_div₀,place_poly,place_poly,taylor_zero,taylor_zero]
    change _ = ((p : K) : L) / ((q : K) : L)
    rw [← RatFunc.coe_coe,← RatFunc.coe_coe]
    rfl

variable {E F : Type} [Field E] [Field F] [Algebra K E]
  [Algebra ℂ[X] E] [IsScalarTower ℂ[X] K E]

theorem taylor_of_integral {c : ℂ} (f : E →+* F) (g : L →+* F)
    (he : ∀ a : K, f (algebraMap K E a) = g (place c a))
    {x : E} (hi : IsIntegral ℂ[X] x) {y : L} (hy : g y = f x) :
    ∃ p : ℂ⟦X⟧, emb p = y := by
  let ρ := translate c
  obtain ⟨P,hP,h0⟩ := hi
  have hp : IsIntegral ℂ⟦X⟧ y := by
    refine ⟨P.map ρ,hP.map ρ,g.injective ?_⟩
    have h1 : (g.comp emb).comp ρ = f.comp (algebraMap ℂ[X] E) := by
      apply RingHom.ext
      intro a
      change g (emb (ρ a)) = f (algebraMap ℂ[X] E a)
      rw [IsScalarTower.algebraMap_apply ℂ[X] K E,he,place_poly]
      rfl
    rw [hom_eval₂,hy,map_zero]
    have ht := congrArg f h0
    rw [hom_eval₂,map_zero] at ht
    change (P.map ρ).eval₂ (g.comp emb) (f x) = 0
    rw [Polynomial.eval₂_map,h1]
    exact ht
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hp

theorem taylor_derivatives [Differential E] [Differential F] {c : ℂ}
    (f : E →+* F) (g : L →+* F) (hf : ∀ a, f a′ = (f a)′) (hg : ∀ a, g a′ = (g a)′)
    (he : ∀ a : K, f (algebraMap K E a) = g (place c a))
    {x : E} (hi : IsIntegral ℂ[X] x) {y : L} (hy : g y = f x) (k : ℕ) :
    ∃ p : ℂ⟦X⟧, g (emb p) = f (Differential.deriv^[k] x) := by
  obtain ⟨p,hp⟩ := taylor_of_integral f g he hi hy
  induction k with
  | zero => exact ⟨p,by rw [hp,hy]; rfl⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨PowerSeries.derivative ℂ q,?_⟩
    rw [Function.iterate_succ_apply',hf,← hq,← hg,← deriv_emb]
    rfl

omit [Algebra ℂ[X] E] [IsScalarTower ℂ[X] K E] in
theorem taylor_product {c : ℂ} (f : E →+* F) (g : L →+* F)
    (he : ∀ a : K, f (algebraMap K E a) = g (place c a))
    (s : Finset E) (v : E → E)
    (h : ∀ x ∈ s, ∃ p : ℂ⟦X⟧, g (emb p) = f (v x))
    {a : K} (ha : algebraMap K E a = ∏ x ∈ s, v x) :
    ∃ p : ℂ⟦X⟧, emb p = place c a := by
  classical
  have hh (x : E) : ∃ p : ℂ⟦X⟧, x ∈ s → g (emb p) = f (v x) := by
    by_cases hx : x ∈ s
    · obtain ⟨p,hp⟩ := h x hx
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun hm => (hx hm).elim⟩
  choose u hu using hh
  refine ⟨∏ x ∈ s, u x,g.injective ?_⟩
  rw [← he,ha,map_prod,map_prod,map_prod]
  exact Finset.prod_congr rfl hu

end
end BinomialPowerSums.SeedGalois
