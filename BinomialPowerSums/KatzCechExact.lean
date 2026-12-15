import BinomialPowerSums.KatzCechTotal
import BinomialPowerSums.BasisQuasiIso
import BinomialPowerSums.ModuleCatQuasiIsoCriteria
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologySequence

/-!
# Exactness and lower bounds for the ordered Čech total

Exactness of the three complexes on all open subsets of each intersection
implies exactness after totalization, including on sections.
-/
namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite HomologicalComplex Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {X : TopCat.{0}} {σ : Type} [LinearOrder σ]
variable (U : σ → Opens X) (A : Cx X)

abbrev ev (V : Opens X) : Sh X ⥤ ModuleCat.{0} ℚ :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat ℚ)).obj (op V)

private instance ev_zero (V : Opens X) : (ev V).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

instance total_strictlyGE (b : ℤ) [A.IsStrictlyGE b] : (total U A).IsStrictlyGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext s
  have h := A.isZero_of_isStrictlyGE b (n - deg s) (by omega)
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op (V.unop ⊓ meet U s)))
    (h.eq_of_src (𝟙 _) 0)) (x s)

private abbrev P (X : TopCat.{0}) := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)
private abbrev T (X : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)

private instance pre_zero (X : TopCat.{0}) : (P X).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

theorem shortExact_of_sections (S : ShortComplex (Sh X))
    (h : ∀ V : Opens X, (S.map (ev V)).ShortExact) : S.ShortExact := by
  let : (P X).PreservesZeroMorphisms := pre_zero X
  let a := (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).counit
  let e : (S.map (P X)).map (T X) ≅ S :=
    ShortComplex.isoMk (asIso (a.app S.X₁)) (asIso (a.app S.X₂)) (asIso (a.app S.X₃))
      (a.naturality S.f).symm (a.naturality S.g).symm
  apply ShortComplex.shortExact_of_iso e
  refine BasisSheafification.shortExact_of_basis (fun i : Opens X => i) ?_ (S.map (P X)) h
  exact Opens.isBasis_iff_nbhd.mpr (fun {W} {_} hx => ⟨W,⟨W,rfl⟩,hx,le_rfl⟩)

variable (S : ShortComplex (Cx X))
variable (h : ∀ (s : Cell σ) (V : Opens X) (n : ℤ),
  ((S.map (HomologicalComplex.eval _ _ n)).map (ev (V ⊓ meet U s))).ShortExact)

include h in
theorem total_sections_shortExact (V : Opens X) (n : ℤ) :
    (((S.map (totalFunctor U)).map (HomologicalComplex.eval _ _ n)).map (ev V)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    choose y hy using fun s => (ShortComplex.moduleCat_exact_iff _).mp
      (h s V (n-deg s)).exact (x s) (congrFun hx s)
    exact ⟨y,funext hy⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y he
    exact funext fun s => (ModuleCat.mono_iff_injective _).mp
      (h s V (n-deg s)).mono_f (congrFun he s)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    choose y hy using fun s => (ModuleCat.epi_iff_surjective _).mp (h s V (n-deg s)).epi_g (x s)
    exact ⟨y,funext hy⟩

include h in
theorem total_shortExact : (S.map (totalFunctor U)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact shortExact_of_sections _ fun V => total_sections_shortExact U S h V n

end
end BinomialPowerSums.KatzCech
