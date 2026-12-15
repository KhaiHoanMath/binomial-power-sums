import BinomialPowerSums.SeedBlocksTaylorProducts
import BinomialPowerSums.SeedBlocksRegular
import BinomialPowerSums.JetProductPolynomial

/-!
# Excluding nontrivial finite orbits unramified on the affine line

A polynomial multiple of the orbit consists of integral elements.
At each finite point the product of their k-th derivatives is regular
and hence polynomial. The Euler lattice at infinity forces that product
to vanish for some k. Integrating in the field of solutions then shows
that the orbit comes from a single rational function.
-/

namespace BinomialPowerSums.SeedGalois

open ComplexSeed PascalRows PrimeJet
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 5500

local instance sbUnramDiffL : Differential L := ⟨CompanionJets.laurentD⟩

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
  {u : ℕ → ℂ} {n m : ℕ} (B : Frame n E)

local notation "ι" => algebraMap K E
local notation "π" => algebraMap ℂ[X] K

theorem Frame.orbit_of_polynomial (hgen : B.field = ⊤)
    (hm : Least u n) (he : B.D = connection hm) (hbal : Balanced u)
    {x : E} {s : Finset E} (hs : FiniteOrbit x s)
    (hpol : ∀ k : ℕ, ∀ a : K, ι a = ∏ y ∈ s, Differential.deriv^[k] y →
       ∃ p : ℂ[X], π p = a) :
    ∃ a : K, ι a = x := by
  have hf : FixedBase E := fun y => (B.fixed hgen y).mp
  obtain ⟨k,hk⟩ := Infinity.polynomial_product s ⟨_,hs.self⟩ (fun y hy =>
    Infinity.generated_good B hgen hm he hbal (hs.algebraic hf hy))
  obtain ⟨a,ha⟩ := hs.derivatives hf k
  obtain ⟨p,hp⟩ := hpol k a ha
  have hz := hk p (by rw [hp,ha])
  rw [← hp,hz,map_zero,map_zero] at ha
  obtain ⟨y,hy,hd⟩ := Finset.prod_eq_zero_iff.mp ha.symm
  have hc (z : E) (hz : z′ = 0) : ∃ c : ℂ, z = ι (algebraMap ℂ K c) := by
    obtain ⟨c,rfl⟩ := (B.constants _).mp hz
    exact ⟨c,IsScalarTower.algebraMap_apply ℂ K E c⟩
  obtain ⟨b,hb⟩ := base_of_nilpotent_deriv hc y k hd
  obtain ⟨σ,rfl⟩ := (hs y).mp hy
  exact ⟨b,σ.val.injective (by rw [σ.val.commutes,hb])⟩

variable {F : Type} [Field F] [Differential F]
  (f : E →+* F) (g : L →+* F) (hf : ∀ a, f a′ = (f a)′) (hg : ∀ a, g a′ = (g a)′)
  (hfg : ∀ a : K, f (algebraMap K E a) = g (algebraMap K L a))
include hf hg hfg

theorem Frame.orbit_of_unramified (hgen : B.field = ⊤)
    (hm : Least u n) (he : B.D = connection hm) (hbal : Balanced u)
    (hn : 0 < n) (hy : ManyTaylor u n) (hd : 0 < m)
    {x : E} {s : Finset E} (hs : FiniteOrbit x s)
    (hvar : ∀ y ∈ s, SmallVariation B m y)
    (hzero : ∀ y ∈ s, IsAlgebraic K y → ∃ z : L, g z = f y) :
    ∃ a : K, ι a = x := by
  let _ : Algebra ℂ[X] E := ((ι).comp π).toAlgebra
  have : IsScalarTower ℂ[X] K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfixed : FixedBase E := fun y => (B.fixed hgen y).mp
  obtain ⟨p,hp,hi⟩ := integral_scale (hs.algebraic hfixed hs.self)
  obtain ⟨t,ht,hscale⟩ := hs.scale (π p)
  have hbase : ∃ a : K, ι a = ι (π p) * x := by
    apply B.orbit_of_polynomial hgen hm he hbal ht
    intro k a ha
    apply polynomial_of_regular
    intro c
    by_cases hc : c = 0
    · subst c
      have hf0 (a : K) : f (ι a) = g (place 0 a) := by rw [place_zero,hfg]
      refine taylor_product f g hf0 t (Differential.deriv^[k]) ?_ ha
      intro z hz
      obtain ⟨y,hy',rfl⟩ := hscale z hz
      obtain ⟨v,hv⟩ := hzero y hy' (hs.algebraic hfixed hy')
      refine taylor_derivatives f g hf hg hf0 (ht.integral hi _ hz)
        (y := algebraMap K L (π p) * v) ?_ k
      rw [map_mul,map_mul,hfg,hv]
    obtain ⟨G,_,_,_,_,φ,hφ,hder,hx⟩ := B.taylor_descent hgen hm he hn hy hd hc
    refine taylor_product φ (algebraMap L G) hφ t (Differential.deriv^[k]) ?_ ha
    intro z hz
    obtain ⟨y,hy',rfl⟩ := hscale z hz
    have hsmall : SmallVariation B m (ι (π p) * y) := by
      intro σ hσ
      rw [map_mul,σ.val.commutes,hvar _ hy' σ hσ]
    obtain ⟨v,hv⟩ := hx _ hsmall
    exact taylor_derivatives φ (algebraMap L G) hder (fun _ => (deriv_algebraMap _).symm)
      hφ (ht.integral hi _ hz) hv k
  obtain ⟨a,ha⟩ := hbase
  have hne : ι (π p) ≠ 0 := (map_ne_zero_iff ι (ι).injective).mpr (RatFunc.algebraMap_ne_zero hp)
  exact ⟨a / π p,by rw [map_div₀,ha,mul_div_cancel_left₀ _ hne]⟩

end
end BinomialPowerSums.SeedGalois
