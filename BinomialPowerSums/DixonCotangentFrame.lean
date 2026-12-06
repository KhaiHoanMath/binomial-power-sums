import BinomialPowerSums.DixonProperPeriod
import BinomialPowerSums.ParameterKatzOda
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # The invariant cotangent frame on the Dixon affine charts

The tangent vector (F_y,-F_x) to F(x,y)=0 pairs to one with the invariant
differential. Together with the coordinate relations for dx and dy this
exhibits the cotangent module of each complete smooth chart as free of
rank one, including the points where F_y vanishes.
-/
namespace BinomialPowerSums.DixonElliptic.FullAffine
open KaehlerDifferential
open scoped KaehlerDifferential
noncomputable section
variable {k : Type} [Field k] (t : k)
private abbrev J := TrivSqZeroExt (Ring t) (Ring t)
private abbrev fx := dx (x t) (y t)
private abbrev fy := dy (algebraMap k (Ring t) t) (x t) (y t)
private def Xjet : J t := ⟨x t,fy t⟩
private def Yjet : J t := ⟨y t,-fx t⟩

private theorem snd_mul (u v : J t) : (u*v).snd = u.fst*v.snd+u.snd*v.fst := rfl

private theorem jet_equation : equation (C:=J t) (algebraMap k (J t) t) (Xjet t) (Yjet t) = 0 := by
  apply TrivSqZeroExt.ext
  · change equation (algebraMap k (Ring t) t) (x t) (y t) = 0
    exact satisfies t
  · simp only [equation,pow_succ,pow_zero,one_mul]
    let x := FullAffine.x t
    let y := FullAffine.y t
    let τ := algebraMap k (Ring t) t
    change (y*(-fx t)+(-fx t)*y) + ((x+τ)*(-fx t)+(fy t+0)*y) -
      (x*x*fy t+(x*fy t+fy t*x)*x) = 0
    dsimp [x,y,τ,fx,fy,dx,dy]
    ring

private def jetPoint := pointMap t (Xjet t) (Yjet t) (jet_equation t)

private theorem jet_fst (a : Ring t) : (jetPoint t a).fst = a := by
  have h : (TrivSqZeroExt.fstHom k (Ring t) (Ring t)).comp (jetPoint t) = AlgHom.id k (Ring t) := by
    apply point_ext
    · change (jetPoint t (x t)).fst = x t
      rw [jetPoint,pointMap_x]
      rfl
    · change (jetPoint t (y t)).fst = y t
      rw [jetPoint,pointMap_y]
      rfl
  exact DFunLike.congr_fun h a

/-- The invariant vector field obtained from a tangent point over the dual numbers. -/
def invariantVector : Derivation k (Ring t) (Ring t) :=
  Derivation.mk' (((TrivSqZeroExt.sndHom (Ring t) (Ring t)).restrictScalars k).comp (jetPoint t).toLinearMap)
    (fun a b => by
      change (jetPoint t (a*b)).snd = a*(jetPoint t b).snd+b*(jetPoint t a).snd
      rw [map_mul,snd_mul,jet_fst,jet_fst,mul_comm ((jetPoint t a).snd) b])

private theorem vector_x : invariantVector t (x t) = fy t := by
  change (jetPoint t (x t)).snd = _
  rw [jetPoint,pointMap_x]
  rfl

private theorem vector_y : invariantVector t (y t) = -fx t := by
  change (jetPoint t (y t)).snd = _
  rw [jetPoint,pointMap_y]
  rfl

variable (hΔ : t^3*(1-27*t)≠0)

/-- The invariant regular one-form pairs to one with the invariant vector field. -/
theorem dual_invariant :
    (invariantVector t).liftKaehlerDifferential (invariantForm t hΔ) = 1 := by
  unfold invariantForm
  rw [map_sub,map_smul,map_smul,Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D,vector_x,vector_y]
  change (partials t hΔ).choose_spec.choose * fy t - (partials t hΔ).choose * (-fx t) = 1
  rw [mul_neg,sub_neg_eq_add,add_comm]
  exact (partials t hΔ).choose_spec.choose_spec

/-- The invariant form is a basis on the complete affine chart. -/
def invariantFrame : Ω[Ring t⁄k] ≃ₗ[Ring t] (Ring t) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (Ring t) _ (invariantForm t hΔ)) <| by
    constructor
    · intro a b hab
      have h := congrArg (invariantVector t).liftKaehlerDifferential hab
      change (invariantVector t).liftKaehlerDifferential (a • invariantForm t hΔ) =
        (invariantVector t).liftKaehlerDifferential (b • invariantForm t hΔ) at h
      simpa only [map_smul,dual_invariant,smul_eq_mul,mul_one] using h
    · intro w
      exact Submodule.mem_span_singleton.mp ((span_invariant t hΔ) ▸ (Submodule.mem_top : w∈⊤))).symm

/-- Both affine charts have a genuine cotangent basis indexed by one coordinate. -/
def invariantBasis : Module.Basis (Fin 1) (Ring t) Ω[Ring t⁄k] :=
  (Module.Basis.singleton (Fin 1) (Ring t)).map (invariantFrame t hΔ).symm


/-- Pullback of the invariant basis to an arbitrary localization of a complete chart. -/
def localizedInvariantBasis (M : Submonoid (Ring t)) (S : Type*)
    [CommRing S] [Algebra k S] [Algebra (Ring t) S] [IsScalarTower k (Ring t) S]
    [IsLocalization M S] : Module.Basis (Fin 1) S Ω[S⁄k] :=
  (invariantBasis t hΔ).ofIsLocalizedModule S M (map k k (Ring t) S)

end
end BinomialPowerSums.DixonElliptic.FullAffine

namespace BinomialPowerSums.DixonElliptic.FullAffine
open RelativePeriodAlgebra ParameterCotangent
noncomputable section
local notation "K" => RatFunc ℚ
variable (t : K) (hΔ : t^3*(1-27*t)≠0)

include hΔ in
/-- On every localized chart of the proper family the cotangent sequence
for wedging with dt, projecting absolute forms to relative forms, is
short exact in each positive degree. -/
theorem parameterSequence_exact (M : Submonoid (Ring t)) (S : Type*) [CommRing S]
    [Algebra ℚ S] [Algebra K S] [Algebra (Ring t) S]
    [IsScalarTower ℚ K S] [IsScalarTower K (Ring t) S] [IsLocalization M S]
    (P : Derivation ℤ S S)
    (hP : ∀ c : K, P (algebraMap K S c) = algebraMap K S (rationalParameter.deriv c))
    (m : ℕ) :
    Function.Injective (wedgeDz P hP m) ∧
      Function.Exact (wedgeDz P hP m) (projection (S:=S) (m+1)) ∧
      Function.Surjective (projection (S:=S) (m+1)) :=
  cotangent_short_exact P hP (localizedInvariantBasis t hΔ M S) m

end
end BinomialPowerSums.DixonElliptic.FullAffine
