import BinomialPowerSums.KatzCycleClasses
import BinomialPowerSums.KatzAbsoluteComparison
import BinomialPowerSums.GeometricDegreeLattice

/-!
# The Gauss–Manin action on global Čech representatives

For a closed cochain, any absolute lift whose differential is the
image of a kernel cochain computes the derivative. We incorporate
the shift and the Euler scalar in a single map on the kernel.
-/

namespace BinomialPowerSums.KatzAbsolute

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior KatzCech ParameterCotangent RelativePeriodAlgebra DivisorialLog
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
local notation "K" => RatFunc ℚ
local notation "z₀" => (RatFunc.X : K)

variable {σ : Type} [LinearOrder σ]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (.of K)) (U : σ → Opens Y) (m : ℤ)

theorem global_d (A : Cx (TopCat.of Y)) (x : Row U A m ⊤) :
    (global (total U A)).d m (m+1) x = d U A m ⊤ x := by
  change ((total U A).d m (m+1)).hom.app (op ⊤) x = _
  rw [total_d]
  rfl

abbrev relative := Row U (sequence p).X₃ m ⊤
abbrev absolute := Row U (sequence p).X₂ m ⊤
abbrev kernelTerm := Row U (sequence p).X₁ (m+1) ⊤

def shiftedEuler (a : kernelTerm p U m) : relative p U m :=
  mapRows U m ⊤ (scalar p z₀) (mapRows U m ⊤ (delay p).hom
    (shiftRows U (sequence p).X₁ m ⊤ a))

variable [Smooth p] (h : iSup U = ⊤)
    (ha : ∀ t : Cell σ, IsAffineOpen (X:=Y) (meet U t))

include ha in
theorem closed_shifted (a : kernelTerm p U m) (b : absolute p U m)
    (hb : d U (sequence p).X₂ m ⊤ b = mapRows U (m+1) ⊤ (sequence p).f a) :
    d U (sequence p).X₃ m ⊤ (shiftedEuler p U m a) = 0 := by
  have hb' : (global (cech p U).X₂).d m (m+1) b =
      ((cech p U).f.f (m+1)).hom.app (op ⊤) a :=
    (global_d U m (sequence p).X₂ b).trans hb
  have hc := delay_closed p U m a (lift_closed p U m ha a b hb')
  unfold shiftedEuler
  erw [d_map U m ⊤ (scalar p z₀)]
  change mapRows U (m+1) ⊤ (scalar p z₀) (d U (sequence p).X₃ m ⊤
    (((cechDelay p U).hom.f m).hom.app (op ⊤) a)) = 0
  erw [← global_d,hc,map_zero]

variable [Fintype σ] [IsSeparated p]

local notation "H" => hypercohomology (sheafDeRhamComplex p) m

/-- The actual cohomology class on cycles, extended additively. -/
def value (h : iSup U = ⊤)
    (ha : ∀ t : Cell σ, IsAffineOpen (X:=Y) (meet U t)) : relative p U m →+ H :=
  (ordinaryIso p U h ha m).hom.hom.toAddMonoidHom.comp
    (quotient (cochains p U) m).toAddMonoidHom

omit [Smooth p] in
theorem value_of_cycle (v : H) : ∃ x, d U (sequence p).X₃ m ⊤ x = 0 ∧ value p U m h ha x = v := by
  let e := ordinaryIso p U h ha m
  obtain ⟨x,hx,he⟩ := representative (cochains p U) m (e.inv v)
  refine ⟨x,(global_d U m _ x).symm.trans hx,?_⟩
  change e.hom (quotient (cochains p U) m x) = v
  rw [he,← ConcreteCategory.comp_apply,e.inv_hom_id]
  rfl

omit [Smooth p] in
theorem value_smul (a : K) (x : relative p U m) (hx : d U (sequence p).X₃ m ⊤ x = 0) :
    value p U m h ha (mapRows U m ⊤ (scalar p a) x) = a • value p U m h ha x := by
  have e := quotient_map (cochains p U) m (multiply p U a) ((global_d U m _ x).trans hx)
  exact (congrArg (ordinaryIso p U h ha m).hom e).trans (ordinaryIso_scalar p U h m ha a _)


omit [Smooth p] in
theorem value_exact (i : ℤ) (x : (cochains p U).X i) :
    value p U m h ha ((cochains p U).d i m x) = 0 := by
  let e := ordinaryIso p U h ha m
  change e.hom (quotient (cochains p U) m ((cochains p U).d i m x)) = 0
  rw [quotient_d,map_zero]

theorem value_euler (x : relative p U m) (hx : d U (sequence p).X₃ m ⊤ x = 0)
    (a : kernelTerm p U m) (b : absolute p U m)
    (hb : d U (sequence p).X₂ m ⊤ b = mapRows U (m+1) ⊤ (sequence p).f a)
    (hg : mapRows U m ⊤ (sequence p).g b = x) :
    value p U m h ha (shiftedEuler p U m a) =
      euler (gaussManinConnection p m) (value p U m h ha x) := by
  let M := cochains p U
  let e := ordinaryIso p U h ha m
  have hb' : (global (cech p U).X₂).d m (m+1) b =
      ((cech p U).f.f (m+1)).hom.app (op ⊤) a :=
    (global_d U m (sequence p).X₂ b).trans hb
  have ha' := lift_closed p U m ha a b hb'
  let y : relative p U m := ((cechDelay p U).hom.f m).hom.app (op ⊤) a
  have hy : M.d m (m+1) y = 0 := delay_closed p U m a ha'
  have hd : (gaussManinConnection p m).deriv (value p U m h ha x) = value p U m h ha y := by
    obtain ⟨v,hv⟩ := cycle_lift M m ((global_d U m _ x).trans hx)
    obtain ⟨w,hw⟩ := cycle_lift M m hy
    change (gaussManinConnection p m).deriv (e.hom (quotient M m x)) =
      e.hom (quotient M m y)
    rw [← hv,← hw,quotient_i,quotient_i]
    exact ordinaryIso_deriv p U h m ha v w a b ha' hb' (hg.trans hv.symm) hw.symm
  have hs := value_smul p U m h ha z₀ y ((global_d U m _ y).symm.trans hy)
  change _ = z₀ • (gaussManinConnection p m).deriv (value p U m h ha x) -
    ((0:ℚ):K) • value p U m h ha x
  rw [Rat.cast_zero,zero_smul,sub_zero,hd]
  exact hs

end
end BinomialPowerSums.KatzAbsolute
