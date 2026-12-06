import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso

namespace BinomialPowerSums

open CategoryTheory

set_option backward.isDefEq.respectTransparency false in
/-- A map of short complexes of modules is a quasi-isomorphism when it
reflects boundaries on cycles and every target cycle is cohomologous to an image. -/
theorem moduleCat_quasiIso_of_cycles {K : Type*} [Ring K]
    {S T : ShortComplex (ModuleCat K)} (f : S ⟶ T)
    (hinj : ∀ a : S.X₂, S.g a = 0 → ∀ b : T.X₁, T.f b = f.τ₂ a → ∃ v : S.X₁, S.f v = a)
    (hsurj : ∀ z : T.X₂, T.g z = 0 → ∃ a : S.X₂, S.g a = 0 ∧ ∃ b : T.X₁, T.f b + f.τ₂ a = z) :
    ShortComplex.QuasiIso f := by
  let γ : ShortComplex.LeftHomologyMapData f S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData := default
  apply γ.quasiIso_iff.mpr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hk (a : LinearMap.ker S.g.hom) : (γ.φK a).1 = f.τ₂ a.1 := congr($(γ.commi) a)
  have hπ (a : LinearMap.ker S.g.hom) :
      γ.φH (Submodule.Quotient.mk a) = Submodule.Quotient.mk (γ.φK a) := congr($(γ.commπ) a)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hπ] at hx
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    obtain ⟨v,hv⟩ := hinj a.1 a.2 b ((congrArg Subtype.val hb).trans (hk a))
    exact ⟨v,Subtype.ext hv⟩
  · intro y
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a,ha,b,hb⟩ := hsurj z.1 z.2
    let a' : LinearMap.ker S.g.hom := ⟨a,ha⟩
    refine ⟨Submodule.Quotient.mk a',?_⟩
    rw [hπ]
    apply (Submodule.Quotient.eq' _).mpr
    refine ⟨b,Subtype.ext ?_⟩
    change T.f b = -(γ.φK a').1 + z.1
    rw [← hb,hk]
    change T.f b = -(f.τ₂ a) + (T.f b + f.τ₂ a)
    abel

end BinomialPowerSums
