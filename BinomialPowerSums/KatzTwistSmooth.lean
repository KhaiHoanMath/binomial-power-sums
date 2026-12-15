import BinomialPowerSums.KatzTwistAtlas
import BinomialPowerSums.KatzOrderPresheaf

/-!
# Smoothness, local parameter lifts and torsion-freeness

A smooth projective model supplies a smooth algebra of functions on
each nonempty intersection of the coordinate cover. Its relative forms
are vector spaces over the parameter field. Thus all the coordinate
lattices in these spaces are torsion-free as abelian groups.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ProjectivePolynomialChart SchemeForms
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

local notation "K" => RatFunc ℚ

variable {σ : Type} [Fintype σ] [LinearOrder σ]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K)

open RelativePeriodAlgebra KaehlerLie
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

variable [Smooth p] [IsClosedImmersion e] (he : e ≫ structureMap σ K = p)

theorem smooth_algebra {V : Y.Opens} (hV : IsAffineOpen V) :
    Algebra.Smooth K ((regularAlgebras p).obj (op V)) := by
  let f := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  apply RingHom.smooth_algebraMap.mp
  change ((p.appLE ⊤ V le_top).hom.comp f.toRingHom).Smooth
  exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective f.bijective)
    (p.smooth_appLE (isAffineOpen_top _) hV le_top)

theorem smooth (U : Finset σ) (hU : U.Nonempty) :
    Algebra.FormallySmooth K ((topAtlas p e he).A U) := by
  have h : IsAffineOpen (⊤ ⊓ region e U) := by
    rw [top_inf_eq]
    exact isAffine_region e U hU
  have : Algebra.Smooth K ((topAtlas p e he).A U) := smooth_algebra p h
  infer_instance

def lifts (U : Finset σ) (hU : U.Nonempty) : Lift K ((topAtlas p e he).A U) := by
  have := smooth p e he U hU
  let h := SmoothParameterLift.exists_derivation K ((topAtlas p e he).A U)
  exact ⟨h.choose,h.choose_spec⟩

private theorem integer_cancel {E : Type} [AddCommGroup E] [Module K E]
    (x : E) (p : ℕ) (hp : p.Prime) (hx : p • x = 0) : x = 0 := by
  have he : (p : K) • x = 0 := (Nat.cast_smul_eq_nsmul K p x).trans hx
  exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

omit [Smooth p] in
theorem torsion_free (n : ℕ) (s : Finset K) (U : Finset σ)
    (x : ((topAtlas p e he).presheaf s n).M U) (q : ℕ) (hq : q.Prime) (hx : q • x = 0) :
    x = 0 := by
  let P := topAtlas p e he
  have hz := congrArg (fun v : (P.presheaf s n).M U => (v : P.lattice s n U).val) hx
  exact Subtype.ext (integer_cancel (x : P.lattice s n U).val q hq hz)

end
end BinomialPowerSums.KatzProjective
