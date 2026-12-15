import BinomialPowerSums.ComparisonDescentInjective
import BinomialPowerSums.ComparisonDescentResolution
import BinomialPowerSums.VectorSheafDerivedScalars

/-!
# Comparison with global hypercohomology of an open subspace

Both functors derive evaluation of the same sections. Exact restriction
and preservation of injective objects give a natural isomorphism.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OpenHypercohomology
noncomputable section
universe u
variable {X Y : TopCat.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
attribute [local instance] HasDerivedCategory.standard

variable (K : Type u) [Field K] (j : Y ⟶ X) (hj : Topology.IsOpenEmbedding j)

abbrev pull := hj.sheafPullback (ModuleCat.{u} K)

theorem pull_additive : (pull K j hj).Additive := ⟨rfl⟩

theorem pull_zero : (pull K j hj).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

theorem pull_colimits : PreservesFiniteColimits (pull K j hj) :=
  preservesFiniteColimits_of_natIso (hj.sheafPullbackIso (ModuleCat K))

theorem pull_limits : PreservesFiniteLimits (pull K j hj) := by
  let G := sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} K)
  let : G.Full := (fullyFaithfulSheafToPresheaf _ _).full
  let : G.Faithful := (fullyFaithfulSheafToPresheaf _ _).faithful
  have : PreservesFiniteLimits (pull K j hj ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} K) ⋙ (Functor.whiskeringLeft _ _ _).obj hj.functor.op))
  exact preservesFiniteLimits_of_reflects_of_preserves (pull K j hj) G

attribute [local instance] pull_additive pull_zero pull_limits pull_colimits

variable (q : ℤ)

private abbrev G := (pull K j hj).mapCochainComplexPlus
private abbrev ev := localize K X ⋙ openH K (hj.functor.obj ⊤) q
private abbrev onY := G K j hj ⋙ VectorSheafScalars.derived K Y q
private abbrev inj := (InjectiveObject.ι (Sheaves K X)).mapCochainComplexPlus

private theorem invert_open : (CochainComplex.Plus.quasiIso (Sheaves K X)).IsInvertedBy
    (ev K j hj q) := by
  intro A B f hf
  have : IsIso ((localize K X).map f) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff f.hom).mpr hf
  exact (openH K (hj.functor.obj ⊤) q).map_isIso ((localize K X).map f)

private theorem invert_Y : (CochainComplex.Plus.quasiIso (Sheaves K X)).IsInvertedBy
    (onY K j hj q) := by
  intro A B f hf
  have : QuasiIso f.hom := hf
  have : (pull K j hj).Additive := pull_additive K j hj
  have : PreservesFiniteLimits (pull K j hj) := pull_limits K j hj
  have : PreservesFiniteColimits (pull K j hj) := pull_colimits K j hj
  exact VectorSheafScalars.derived_inverts K Y q ((G K j hj).map f)
    (HomologicalComplex.quasiIso_map_of_preservesHomology f.hom (pull K j hj))

def onOpenIso : onY K j hj q ≅ ev K j hj q := by
  let α := Functor.whiskerLeft (G K j hj) (VectorSheafScalars.comparison K Y q)
  let β := sectionsCompare (K:=K) (hj.functor.obj ⊤) q
  apply InjectiveComparison.iso α β (invert_Y K j hj q) (invert_open K j hj q)
  · intro I
    let J := (inj K (X:=X)).obj I
    have (n : ℤ) : Injective (J.obj.X n) := (I.obj.X n).property
    have (n : ℤ) : Injective (((G K j hj).obj J).obj.X n) :=
      pull_injective j hj (J.obj.X n) (K:=K)
    exact VectorSheafScalars.comparison_isIso K Y q ((G K j hj).obj J)
  · intro I
    have (n : ℤ) : Injective (((inj K (X:=X)).obj I).obj.X n) := (I.obj.X n).property
    exact sectionsCompare_iso _ _ ((inj K (X:=X)).obj I)

end
end BinomialPowerSums.AffineComparison
