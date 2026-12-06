import BinomialPowerSums.CartierResidueNormalization
import BinomialPowerSums.LogBoundaryPullback

/-! # Poincaré residue after changing the local equation by a unit

On a chart with divisor t = 0, the logarithmic form dlog(ut) ∧ j*η,
with u an ambient unit, has the same residue as dlog(t) ∧ j*η.
The difference is the restriction of the specific regular form dlog(u) ∧ η.
The formula applies in every degree, including when η is a function. -/

namespace BinomialPowerSums.CartierFrameResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CartierLogLocalization
open scoped ExteriorAlgebra Classical
universe u
variable {K A S : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
variable [Algebra A S] [IsScalarTower K A S] {d n : ℕ} {t : A}

/-- Left exterior product by a genuine Kähler differential, bilinear in
its two arguments. -/
def wedgeOne {B : Type u} [CommRing B] [Algebra K B] (n : ℕ) :
    Ω[B⁄K] →ₗ[B] (⋀[B]^n Ω[B⁄K]) →ₗ[B] ⋀[B]^(n+1) Ω[B⁄K] :=
  exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp (exteriorPower.ιMulti B (n+1)).curryLeft

private theorem wedgeOne_wedge {B : Type u} [CommRing B] [Algebra K B] (a : Ω[B⁄K]) (z : Fin n → Ω[B⁄K]) :
    wedgeOne n a (exteriorPower.ιMulti B n z) = exteriorPower.ιMulti B (n+1) (Fin.cons a z) := by
  change exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti B (n+1)).curryLeft a) (exteriorPower.ιMulti B n z) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem wedgeOne_pullback (a : Ω[A⁄K]) (η : ⋀[A]^n Ω[A⁄K]) :
    exteriorPullback K A S (n+1) (wedgeOne n a η) =
      wedgeOne n (map K K A S a) (exteriorPullback K A S n η) := by
  have h : η ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n (M:=Ω[A⁄K]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,rfl⟩ := hz
    rw [wedgeOne_wedge,exteriorPullback_wedge,exteriorPullback_wedge,wedgeOne_wedge]
    exact congrArg (exteriorPower.ιMulti S (n+1)) (Fin.comp_cons (map K K A S) a v)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul a x _ hx =>
    simp only [map_smul,hx]
    rw [← IsScalarTower.algebraMap_smul S a,map_smul,IsScalarTower.algebraMap_smul]

variable [IsLocalization.Away t S] (F : Frame K A t d)
local notation "vL" => (fun _ : Unit => equation (S:=S) t)

/-- A normalized residue formula valid for every local generator `ut` of the
given Cartier ideal. The equality in the punctured exterior power singles out
the genuine logarithmic wedge before computing the residue. -/
theorem intrinsicResidue_changedEquation (n : ℕ) (u : Aˣ) (η : ⋀[A]^n Ω[A⁄K]) :
    ∃ x : weightSpace (K:=K) (A:=A) vL (n+1) 1,
      x.val = wedgeOne n (dlog (Units.map (algebraMap A S).toMonoidHom u * equation (S:=S) t))
        (exteriorPullback K A S n η) ∧ intrinsicResidue F n x = exteriorPullback K A (DivisorRing t) n η := by
  let reg := wedgeOne n (dlog (K:=K) u) η
  let z := intrinsicLogEquiv (S:=S) F (n+1) (incl F (n+1) reg)
  have hz : z.val = exteriorPullback K A S (n+1) reg := onComplement_incl F (n+1) reg
  have hres : intrinsicResidue F n z = 0 := (intrinsicResidue_exact F n z).mpr ⟨reg,hz.symm⟩
  refine ⟨z+normalExtension (t:=t) n η,?_,?_⟩
  · change z.val + wedgeOne n (dlog (equation t)) (exteriorPullback K A S n η) = _
    rw [hz,dlog_mul,map_add,LinearMap.add_apply]
    change exteriorPullback K A S (n+1) (wedgeOne n (dlog u) η) + _ = _
    rw [wedgeOne_pullback,map_dlog]
  · rw [map_add,hres,zero_add,intrinsicResidue_normalExtension]

end
end BinomialPowerSums.CartierFrameResidue
