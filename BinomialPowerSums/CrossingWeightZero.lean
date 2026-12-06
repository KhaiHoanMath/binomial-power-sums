import BinomialPowerSums.LogBoundaryEquations
import BinomialPowerSums.SplitExteriorPullback
import BinomialPowerSums.AffineExteriorLocalization
import BinomialPowerSums.CartierLogLocalization

/-! # The regular term of the pole-weight filtration

In every degree W₀ is precisely the image of regular Kähler forms,
independently of the equations. On a flat SNC chart the localization
embeds the ambient ring, so its free regular forms embed as well. -/
namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham
open scoped Classical ExteriorAlgebra
universe v
variable {K A S : Type v} {I : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]

theorem regularOne_eq_range : regularOne (K:=K) (A:=A) (S:=S) = (KaehlerDifferential.map K K A S).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨D K A a,KaehlerDifferential.map_D K K A S a⟩
  · rintro _ ⟨z,rfl⟩
    exact CartierLogLocalization.map_form_regular _

/-- The zeroth weight in every degree is exactly the true image of
regular exterior Kähler forms. -/
theorem weight_zero_eq_range (u : I→Sˣ) (n : ℕ) :
    weight (K:=K) (A:=A) u n 0 = (exteriorPullback K A S n).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,J,hJ,_,hr,rfl⟩
    have hJ' : J=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
    subst J
    have h (i : Fin n) : a i ∈ (KaehlerDifferential.map K K A S).range :=
      regularOne_eq_range (K:=K) (A:=A) (S:=S) ▸ hr i (Finset.notMem_empty i)
    choose f hf using h
    exact ⟨exteriorPower.ιMulti A n f,(exteriorPullback_wedge K A S f).trans (congrArg (exteriorPower.ιMulti S n) (funext hf))⟩
  · rintro _ ⟨x,rfl⟩
    have hx := (exteriorPower.ιMulti_span A n Ω[A⁄K]).ge (show x∈⊤ from trivial)
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨f,rfl⟩ := hz
      rw [exteriorPullback_wedge]
      refine Submodule.subset_span ⟨_,∅,by simp,?_,?_,rfl⟩
      · simp
      · intro i _
        rw [regularOne_eq_range]
        exact ⟨f i,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

variable {d:ℕ}
private theorem free_local_injective {R B X Y ι : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (L : Submonoid R)
    [IsLocalization L B] (f : X →ₗ[R] Y) [IsLocalizedModule L f]
    (b : Module.Basis ι R X) (hi : Function.Injective (algebraMap R B)) : Function.Injective f := by
  intro x y h
  obtain ⟨s,hs⟩ := IsLocalizedModule.exists_of_eq (S:=L) h
  change (s:R) • x = (s:R) • y at hs
  apply b.repr.injective
  ext i
  apply hi
  have he := congrArg (fun z : X => algebraMap R B (b.repr z i)) hs
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul] at he
  obtain ⟨v,hv⟩ := IsLocalization.map_units B s
  rw [← hv] at he
  exact v.mul_right_inj.mp he

/-- On an embedded chart with a free cotangent module, all regular
forms survive in the open, so W₀ identifies with the ambient module. -/
def weightZeroEquiv (L : Submonoid A) [IsLocalization L S]
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (hi : Function.Injective (algebraMap A S)) (u : I→Sˣ) (n : ℕ) :
    (⋀[A]^n Ω[A⁄K]) ≃ₗ[A] weight (K:=K) (A:=A) u n 0 := by
  have : IsLocalizedModule L (exteriorPullback K A S n) := UniversalExterior.isLocalizedModule_exteriorPullback L n
  let E := LinearEquiv.ofInjective (exteriorPullback K A S n)
    (free_local_injective L (B:=S) (exteriorPullback K A S n) (b.exteriorPower n) hi)
  exact E.trans (LinearEquiv.ofEq _ _ (weight_zero_eq_range u n).symm)

/-- The weight-zero identification is the canonical restriction and
intertwines the universal exterior differential. -/
theorem weightZeroEquiv_d (L : Submonoid A) [IsLocalization L S]
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (hi : Function.Injective (algebraMap A S)) (u : I→Sˣ)
    (n : ℕ) (x : ⋀[A]^n Ω[A⁄K]) :
    (weightZeroEquiv L b hi u (n+1) (deRhamDifferential (A:=K) n x)).1 =
      deRhamDifferential (A:=K) n (weightZeroEquiv L b hi u n x).1 :=
  UniversalExterior.exteriorPullback_universal_differential n x

end
end BinomialPowerSums.LogBoundary
