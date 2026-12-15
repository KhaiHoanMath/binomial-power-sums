import BinomialPowerSums.JetOrbitReflection
import BinomialPowerSums.SeedDualWronskian

/-!
# Jets over the fixed field of a pointwise stabilizer

Let W be spanned by the columns already adjoined. In the symplectic
case the first-order directions span Wᗮ. In the orthogonal case they
span (W + ℂx)ᗮ as long as this subspace is too large to be totally
isotropic. An ordinary Wronskian turns this dimension into an exact
number of algebraically independent initial derivatives.
-/

namespace BinomialPowerSums.JetOrbit

open Module OrthogonalClosure SymplecticVectorOrbit
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option maxHeartbeats 650000

variable {K E V : Type} [Field K] [Field E] [Algebra K E] [Algebra ℂ E]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : LinearMap.BilinForm ℂ V) (W : Submodule ℂ V) {x : V}

theorem partner (hn : B.Nondegenerate) (hr : B.IsRefl) (hx : x ∉ W) :
    ∃ w ∈ B.orthogonal W, B w x ≠ 0 := by
  by_contra! h
  apply hx
  rw [← B.orthogonal_orthogonal hn hr W]
  exact h

theorem anisotropic (hn : B.Nondegenerate) (hs : B.IsSymm)
    (hb : 2 * finrank ℂ W < finrank ℂ V) :
    ∃ v ∈ B.orthogonal W, B v v ≠ 0 := by
  by_contra! h
  have hi : B.orthogonal W ≤ B.orthogonal (B.orthogonal W) := by
    intro x hx y hy
    have he := h _ ((B.orthogonal W).add_mem hx hy)
    simp only [map_add,LinearMap.add_apply,h _ hx,h _ hy,hs.eq x y] at he
    change B y x = 0
    linear_combination he / 2
  rw [B.orthogonal_orthogonal hn hs.isRefl] at hi
  have he := Submodule.finrank_mono hi
  rw [B.finrank_orthogonal hn] at he
  omega

omit [FiniteDimensional ℂ V] in
theorem extend_null {A : Submodule ℂ V}
    (ha : ∃ v ∈ A, B v v ≠ 0) (L : V →ₗ[ℂ] E)
    (hl : ∀ y ∈ A, B y y ≠ 0 → L y = 0) : ∀ y ∈ A, L y = 0 := by
  obtain ⟨v,hv,hv'⟩ := ha
  have h0 := hl _ hv hv'
  intro y hy
  by_cases h : B y y = 0
  · by_cases hs : B (y+v) (y+v) = 0
    · have ht : B (y-v) (y-v) ≠ 0 := by
        intro he
        apply hv'
        simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,h] at he hs
        linear_combination hs / 2 + he / 2
      simpa only [map_sub,h0,sub_zero] using hl _ (A.sub_mem hy hv) ht
    simpa only [map_add,h0,add_zero] using hl _ (A.add_mem hy hv) hs
  exact hl _ hy h

variable {d : ℕ} (f : Fin d → V →ₗ[ℂ] E)

def combination (a : Fin d → E) : V →ₗ[ℂ] E :=
  ∑ i, a i • f i

omit [FiniteDimensional ℂ V] in
theorem combination_apply (a : Fin d → E) (v : V) :
    combination f a v = ∑ i, a i * f i v := by
  simp [combination,LinearMap.sum_apply]

/-- All isometries fixing W act over the chosen coefficient field. -/
def Lifts (K : Type) [Field K] [Algebra K E] (x : V) : Prop :=
  ∀ g : V ≃ₗ[ℂ] V, (∀ u v, B (g u) (g v) = B u v) →
    (∀ u ∈ W, g u = u) → ∃ σ : E ≃ₐ[K] E, ∀ i, σ (f i x) = f i (g x)

open MvPolynomial

omit [FiniteDimensional ℂ V] in
private theorem kill {P : MvPolynomial (Fin d) K} (hp : aeval (fun i => f i x) P = 0)
    {τ : ℂ → E ≃ₐ[K] E} {v : V} {c : ℂ} (hc : c ≠ 0)
    (hv : ∀ i, Velocity τ (f i x) (algebraMap ℂ E c * f i v)) :
    combination f (fun i => aeval (fun j => f j x) (pderiv i P)) v = 0 := by
  have ht := annihilates hv P hp
  rw [combination_apply]
  apply mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr hc)
  rw [mul_zero,Finset.mul_sum,← ht]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem orthogonal_directions (hn : B.Nondegenerate) (hs : B.IsSymm)
    (hx : x ∉ W) (hb : 2 * finrank ℂ ↥(W ⊔ ℂ ∙ x) < finrank ℂ V)
    (hl : Lifts B W f K x) {P : MvPolynomial (Fin d) K} (hp : aeval (fun i => f i x) P = 0) :
    ∀ v ∈ B.orthogonal (W ⊔ ℂ ∙ x),
      combination f (fun i => aeval (fun j => f j x) (pderiv i P)) v = 0 := by
  obtain ⟨w,hw,hw'⟩ := partner B W hn hs.isRefl hx
  apply extend_null B (anisotropic B _ hn hs hb)
  intro v hv hv'
  have hvx : B v x = 0 := hs.isRefl _ _ (hv x (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self x)))
  have hg (t : ℂ) (u : V) (hu : u ∈ W) : mirror B (v+t • w) u = u := by
    have h0 : B (v+t • w) u = 0 := by
      apply hs.isRefl
      rw [map_add,map_smul,hv u (Submodule.mem_sup_left hu),hw u hu,smul_zero,zero_add]
    rw [mirror_apply,h0,mul_zero,zero_div,zero_smul,sub_zero]
  choose τ hτ using fun t => hl _ (isometry B hs _) (hg t)
  exact kill f hp (τ := τ) (neg_ne_zero.mpr (div_ne_zero
    (mul_ne_zero two_ne_zero hw') hv')) (fun i =>
      reflection_velocity B (f i) hvx hv' (fun t => hτ t i))

theorem symplectic_directions (hn : B.Nondegenerate) (ha : B.IsAlt)
    (hx : x ∉ W) (hl : Lifts B W f K x) {P : MvPolynomial (Fin d) K}
    (hp : aeval (fun i => f i x) P = 0) :
    ∀ v ∈ B.orthogonal W,
      combination f (fun i => aeval (fun j => f j x) (pderiv i P)) v = 0 := by
  let L := combination f (fun i => aeval (fun j => f j x) (pderiv i P))
  have h (v : V) (hv : v ∈ B.orthogonal W) (h0 : B v x ≠ 0) : L v = 0 := by
    have hg (t : ℂ) (u : V) (hu : u ∈ W) : transvection B ha v t u = u := by
      rw [transvection_apply,ha.isRefl _ _ (hv u hu),mul_zero,zero_smul,add_zero]
    choose τ hτ using fun t => hl _ (transvection_preserves B ha v t) (hg t)
    exact kill f hp (τ := τ) h0 fun i => transvection_velocity B (f i) ha (fun t => hτ t i)
  obtain ⟨w,hw,hw'⟩ := partner B W hn ha.isRefl hx
  intro v hv
  by_cases h0 : B v x = 0
  · have he := h _ ((B.orthogonal W).add_mem hv hw) (by
      rw [map_add,LinearMap.add_apply,h0,zero_add]; exact hw')
    rw [map_add,h _ hw hw',add_zero] at he
    exact he
  exact h _ hv h0

end
end BinomialPowerSums.JetOrbit
