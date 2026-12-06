import BinomialPowerSums.AffineDirectImageComparison
import BinomialPowerSums.FaceStratumSheaf

/-! # Direct image on affine inverse-image charts

For each affine open injection into a space, restriction preserves the
principal-cover acyclicity required of injectives. Indeed an injective
sheaf is a summand of a sheaf of arbitrary sections of its stalks, and
restriction of the latter is again a sheaf of arbitrary sections.
-/

namespace BinomialPowerSums.AffineDirectImage

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open AffineRegular AffineCech AffineCechLifting
noncomputable section
universe u
variable {K : Type u} [Field K] {X Y Z : TopCat.{u}} {A : Type u} [CommRing A]
set_option backward.isDefEq.respectTransparency false

/-- The positive principal-cover Čech rows of a direct summand are exact
whenever they are exact for the ambient sheaf. -/
theorem acyclic_of_retract {F G : VectorSheaf K A} (e : Retract F G) (hG : AcyclicOnPrincipalCovers G) :
    AcyclicOnPrincipalCovers F := by
  intro b ι _ f cover n a ha
  have h₁ : differential G f (mapRow f e.i a) = 0 := by
    rw [← mapRow_differential,ha]
    funext s
    exact map_zero _
  obtain ⟨w,hw⟩ := hG b ι f cover n _ h₁
  refine ⟨mapRow f e.r w,?_⟩
  rw [← mapRow_differential,hw]
  funext s
  exact CategoryTheory.congr_fun (congrArg (fun g => g.hom.app (op (chart f s))) e.retract) (a s)

private abbrev res (k : Z ⟶ X) (hk : Topology.IsOpenEmbedding k) : Sh K X ⥤ Sh K Z :=
  hk.sheafPullback (ModuleCat K)

private theorem res_additive (k : Z ⟶ X) (hk : Topology.IsOpenEmbedding k) : (res (K := K) k hk).Additive where
  map_add := rfl

private theorem res_zero (k : Z ⟶ X) (hk : Topology.IsOpenEmbedding k) : (res (K := K) k hk).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private theorem res_colimits (k : Z ⟶ X) (hk : Topology.IsOpenEmbedding k) : PreservesFiniteColimits (res (K := K) k hk) :=
  preservesFiniteColimits_of_natIso (hk.sheafPullbackIso (ModuleCat K))
private theorem res_limits (k : Z ⟶ X) (hk : Topology.IsOpenEmbedding k) : PreservesFiniteLimits (res (K := K) k hk) := by
  let G := sheafToPresheaf (Opens.grothendieckTopology Z) (ModuleCat.{u} K)
  let : G.Full := (fullyFaithfulSheafToPresheaf _ _).full
  let : G.Faithful := (fullyFaithfulSheafToPresheaf _ _).faithful
  have : PreservesFiniteLimits (res (K := K) k hk ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K) ⋙
      (Functor.whiskeringLeft _ _ _).obj hk.functor.op))
  exact preservesFiniteLimits_of_reflects_of_preserves (res (K := K) k hk) G

/-- Discontinuous sections restrict to discontinuous sections of the same
fibers on the open subspace. -/
def restrictDiscontinuous (k : Z ⟶ X) (hk : Topology.IsOpenEmbedding k) (T : X → ModuleCat.{u} K) :
    (res (K := K) k hk).obj (discontinuousSheaf T) ≅ discontinuousSheaf (fun z : Z => T (k z)) := by
  let f : (res (K := K) k hk).obj (discontinuousSheaf T) ⟶ discontinuousSheaf (fun z : Z => T (k z)) :=
    ⟨{ app := fun U => ModuleCat.ofHom {
         toFun := fun a z => a ⟨k z,⟨z,z.2,rfl⟩⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
       naturality := fun _ _ _ => rfl }⟩
  have (U : (Opens Z)ᵒᵖ) : IsIso (f.hom.app U) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let e : U.unop ≃ hk.isOpenMap.functor.obj U.unop := Equiv.Set.image _ _ hk.injective
    exact (Equiv.piCongrLeft' (fun p : hk.isOpenMap.functor.obj U.unop => T p.1) e.symm).bijective
  have : IsIso f.hom := NatIso.isIso_of_isIso_app _
  exact (fullyFaithfulSheafToPresheaf _ _).preimageIso (asIso f.hom)

/-- Restricting an injective sheaf to an affine open gives exact
positive Čech rows on every finite principal cover there. -/
theorem restrict_injective_acyclic (k : PrimeSpectrum.Top A ⟶ X) (hk : Topology.IsOpenEmbedding k)
    (F : Sh K X) [Injective F] : AcyclicOnPrincipalCovers ((res (K := K) k hk).obj F) := by
  let T := fun x : X => F.presheaf.stalk x
  let i := germEmbedding F
  have : Mono i := germEmbedding_mono F
  obtain ⟨r,hr⟩ := Injective.factors (𝟙 F) i
  let e : Retract F (discontinuousSheaf T) := ⟨i,r,hr⟩
  apply acyclic_of_retract (e.map (res (K := K) k hk))
  apply acyclicOnPrincipalCovers_of_iso (restrictDiscontinuous k hk T).symm
  intro b ι _ f h n a ha
  exact discontinuous_row_exact _ f n a ha

/-- The actual criterion on a specified affine open chart of the source. -/
abbrev AcyclicOnChart (k : PrimeSpectrum.Top A ⟶ X) (hk : Topology.IsOpenEmbedding k) (F : Sh K X) : Prop :=
  AcyclicOnPrincipalCovers ((res (K := K) k hk).obj F)

/-- The local Čech criterion gives an adapted class for sections on the
open image of an affine chart. -/
theorem affineChart_adapted (k : PrimeSpectrum.Top A ⟶ X) (hk : Topology.IsOpenEmbedding k) :
    AdaptedClass (eval (hk.functor.obj ⊤)) (AcyclicOnChart (K := K) k hk) := by
  let L := res (K := K) k hk
  let : L.Additive := res_additive k hk
  let : L.PreservesZeroMorphisms := res_zero k hk
  let : PreservesFiniteLimits L := res_limits k hk
  let : PreservesFiniteColimits L := res_colimits k hk
  exact {
    ofIso := fun e hF => acyclicOnPrincipalCovers_of_iso (L.mapIso e) hF
    injectives := fun F _ => restrict_injective_acyclic k hk F
    biprod := by
      intro F G hF hG
      have : PreservesBinaryBiproduct F G L := preservesBinaryBiproduct_of_preservesBinaryProduct L
      exact acyclicOnPrincipalCovers_of_iso (L.mapBiprod F G).symm (acyclicOnPrincipalCovers_biprod hF hG)
    cokernel := fun S hS h₁ h₂ => acyclicOnPrincipalCovers_of_cokernel (S.map L) (hS.map_of_exact L) h₁ h₂
    epi := fun S hS h₁ => epi_sections_of_principal_acyclic (S.map L) (hS.map_of_exact L) h₁ }

attribute [local instance] HasDerivedCategory.standard

/-- Ordinary direct image of a nonnegative complex computes its derived
direct image if the inverse image of each basis member is an affine
chart on which the complex has principal-cover-acyclic terms. -/
theorem isIso_comparison_of_affine_charts (j : X ⟶ Y) (B : Set (Opens Y)) (hb : Opens.IsBasis B)
    (R : B → Type u) [∀ i, CommRing (R i)]
    (k : ∀ i, PrimeSpectrum.Top (R i) ⟶ X) (hk : ∀ i, Topology.IsOpenEmbedding (k i))
    (range : ∀ i, (hk i).functor.obj ⊤ = (Opens.map j).obj i.1)
    (F : CochainComplex (Sh K X) ℕ) (hF : ∀ i n, AcyclicOnChart (k i) (hk i) (F.X n)) :
    IsIso (comparison j F) := by
  apply isIso_comparison_of_basis j B hb (fun i => AcyclicOnChart (k i) (hk i)) _ F hF
  intro i
  rw [← range i]
  exact affineChart_adapted (k i) (hk i)

end
end BinomialPowerSums.AffineDirectImage
