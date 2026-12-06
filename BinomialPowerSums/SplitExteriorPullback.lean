import BinomialPowerSums.SplitLaurentDifferential

/-! # Independence of the frame and pullback of the exterior differential

The formula on a₀ da₁ ∧ ⋯ ∧ daₖ determines an additive map on all
Kähler exterior forms. It follows that commuting frames give the same
exterior differential and that the differential commutes with the
canonical pullback along algebra homomorphisms. This includes restriction
to principal open subsets with a different choice of frame.
-/

namespace BinomialPowerSums.ProductLogResidue.SplitLaurent

noncomputable section
open scoped ExteriorAlgebra
open KaehlerDifferential

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable {d e k : ℕ}

/-- Coefficients times wedges of universal differentials determine every
additive map out of an exterior power. -/
theorem ext_on_exact_generators {M : Type*} [AddCommGroup M]
    (F G : (⋀[A]^k Ω[A⁄K]) →+ M)
    (h : ∀ (a : A) (f : Fin k → A),
      F (a • exteriorPower.ιMulti A k (fun i => D K A (f i))) =
      G (a • exteriorPower.ιMulti A k (fun i => D K A (f i)))) : F = G := by
  apply AddMonoidHom.ext
  intro x
  have hs := exteriorPower.ιMulti_span_of_span A k Ω[A⁄K] (span_range_derivation K A)
  have hx := hs.ge (show x ∈ ⊤ from trivial)
  have hh : ∀ a : A, F (a • x) = G (a • x) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨f,hf⟩ := Set.range_subset_range_iff_exists_comp.mp hv
      subst v
      exact fun a => h a f
    | zero => simp
    | add x y _ _ hx hy => intro a; rw [smul_add, map_add, map_add, hx a, hy a]
    | smul c x _ hx => intro a; rw [smul_smul, hx]
  simpa using hh 1

/-- The exterior differential constructed in a commuting frame is independent
of the choice and ordering of that frame. -/
theorem frameExteriorD_independent (b : Module.Basis (Fin d) A Ω[A⁄K]) (c : Module.Basis (Fin e) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (hc : ∀ i j, Function.Commute (frameDerivative c i) (frameDerivative c j)) (k : ℕ) :
    frameExteriorD b k = frameExteriorD c k := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators
  exact fun a f => (frameExteriorD_exact_generator b hb a f).trans (frameExteriorD_exact_generator c hc a f).symm

variable (K A) (B : Type*) [CommRing B] [Algebra A B] [Algebra K B] [IsScalarTower K A B]

private def scalarRestrictedWedge (k : ℕ) : Ω[B⁄K] [⋀^Fin k]→ₗ[A] (⋀[B]^k Ω[B⁄K]) where
  toMultilinearMap := (exteriorPower.ιMulti B k).toMultilinearMap.restrictScalars A
  map_eq_zero_of_eq' v _ _ h hij := (exteriorPower.ιMulti B k).map_eq_zero_of_eq v h hij

/-- Canonical pullback on exterior Kähler powers along the algebra map.
It sends every wedge to the wedge of the Kähler pullbacks. -/
def exteriorPullback (k : ℕ) : (⋀[A]^k Ω[A⁄K]) →ₗ[A] (⋀[B]^k Ω[B⁄K]) :=
  exteriorPower.alternatingMapLinearEquiv <|
    (scalarRestrictedWedge K A B k).compLinearMap (map K K A B)

theorem exteriorPullback_wedge (v : Fin k → Ω[A⁄K]) :
    exteriorPullback K A B k (exteriorPower.ιMulti A k v) =
      exteriorPower.ιMulti B k (fun i => map K K A B (v i)) := by
  rw [exteriorPullback, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Arbitrary algebra pullback commutes with exterior differentiation when
both charts are expressed in commuting cotangent frames. No compatibility
of the two choices of frame is required. -/
theorem exteriorPullback_d (b : Module.Basis (Fin d) A Ω[A⁄K]) (c : Module.Basis (Fin e) B Ω[B⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (hc : ∀ i j, Function.Commute (frameDerivative c i) (frameDerivative c j)) (w : ⋀[A]^k Ω[A⁄K]) :
    exteriorPullback K A B (k+1) (frameExteriorD b k w) = frameExteriorD c k (exteriorPullback K A B k w) := by
  let lhs := (exteriorPullback K A B (k+1)).toAddMonoidHom.comp (frameExteriorD b k).toAddMonoidHom
  let rhs := (frameExteriorD c k).toAddMonoidHom.comp (exteriorPullback K A B k).toAddMonoidHom
  have he : lhs = rhs := by
    apply ext_on_exact_generators
    intro a f
    change exteriorPullback K A B _ (frameExteriorD b k _) = frameExteriorD c k (exteriorPullback K A B _ _)
    rw [frameExteriorD_exact_generator b hb, exteriorPullback_wedge, map_smul, exteriorPullback_wedge]
    simp_rw [map_D]
    rw [← IsScalarTower.algebraMap_smul B a, frameExteriorD_exact_generator c hc]
    apply congrArg (exteriorPower.ιMulti B (k+1))
    funext i
    induction i using Fin.cases with
    | zero => exact map_D K K A B a
    | succ i => exact map_D K K A B (f i)
  exact DFunLike.congr_fun he w

end
end BinomialPowerSums.ProductLogResidue.SplitLaurent
