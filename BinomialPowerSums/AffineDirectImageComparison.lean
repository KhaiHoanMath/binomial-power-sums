import BinomialPowerSums.AffineHypercohomologyAll
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocallySurjective

/-! # Ordinary and derived direct image on an affine basis

Local lifting on a basis of the target makes the direct image exact in
short exact sequences whose kernels belong to the corresponding acyclic
classes. A resolution of a nonnegative complex by injectives then computes
its derived direct image by the ordinary direct image of the complex.
-/

namespace BinomialPowerSums.AffineDirectImage

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AffineRegular AffineCechLifting
noncomputable section
universe u
variable {K : Type u} [Field K] {X Y : TopCat.{u}}
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

abbrev Sh (K : Type u) [Field K] (X : TopCat.{u}) := TopCat.Sheaf (ModuleCat.{u} K) X
abbrev image (j : X ⟶ Y) := TopCat.Sheaf.pushforward (ModuleCat.{u} K) j
abbrev eval (U : Opens X) : Sh K X ⥤ ModuleCat.{u} K :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat K)).obj (op U)

private instance (j : X ⟶ Y) : (image (K := K) j).Additive where map_add := rfl
private instance (j : X ⟶ Y) : PreservesFiniteLimits (image (K := K) j) :=
  inferInstanceAs (PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat K) j))

/-- Epimorphy of a direct-image map follows from lifting sections on the
inverse images of a basis of the target. -/
theorem epi_image_of_basis (j : X ⟶ Y) (B : Set (Opens Y)) (hB : Opens.IsBasis B)
    {F G : Sh K X} (f : F ⟶ G) (h : ∀ V ∈ B, Epi ((eval (K := K) ((Opens.map j).obj V)).map f)) :
    Epi ((image j).map f) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t x hx
  obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp hB hx
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective _).mp (h V hV)
    ((((image j).obj G).obj.map (homOfLE hVU).op) t)
  exact ⟨V,hVU,⟨a,ha⟩,hxV⟩

/-- The local acyclic class may vary with the basis open. -/
theorem adapted_of_basis (j : X ⟶ Y) (B : Set (Opens Y)) (hb : Opens.IsBasis B)
    (P : B → Sh K X → Prop)
    (h : ∀ i : B, AdaptedClass (eval ((Opens.map j).obj i.1)) (P i)) :
    AdaptedClass (image j) (fun F => ∀ i, P i F) where
  ofIso e hF i := (h i).ofIso e (hF i)
  injectives F hF i := (h i).injectives F hF
  biprod hF hG i := (h i).biprod (hF i) (hG i)
  cokernel S hS hF hG i := (h i).cokernel S hS (hF i) (hG i)
  epi S hS hF := epi_image_of_basis j B hb S.g (fun V hV => (h ⟨V,hV⟩).epi S hS (hF ⟨V,hV⟩))

/-- The bounded-below complex associated to an ordinary nonnegative
complex of sheaves. -/
abbrev bounded (F : CochainComplex (Sh K X) ℕ) : CochainComplex.Plus (Sh K X) :=
  ⟨F.extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- The canonical unit from the direct image of a complex to its derived
direct image. -/
abbrev comparison (j : X ⟶ Y) (F : CochainComplex (Sh K X) ℕ) :=
  (image j).rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj (bounded F))

/-- If the terms of a complex belong to the acyclic classes on the inverse
images of a basis, its ordinary direct image computes its derived direct image. -/
theorem isIso_comparison_of_basis (j : X ⟶ Y) (B : Set (Opens Y)) (hb : Opens.IsBasis B)
    (P : B → Sh K X → Prop) (h : ∀ i : B, AdaptedClass (eval ((Opens.map j).obj i.1)) (P i))
    (F : CochainComplex (Sh K X) ℕ) (hF : ∀ i n, P i (F.X n)) :
    IsIso (comparison j F) := by
  let L := image (K := K) j
  let H := adapted_of_basis j B hb P h
  obtain ⟨I,hI,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective (C := Sh K X) (bounded F) 0
  let W := ((InjectiveObject.ι _).mapCochainComplexPlus.obj I).obj
  let V := (bounded F).obj
  have : W.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
    rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
    exact hI
  have hv (q : ℤ) : ∀ k, P k (V.X q) := by
    cases q with
    | ofNat n => exact H.ofIso (F.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).symm (fun k => hF k n)
    | negSucc n => exact H.injectives _ (V.isZero_of_isStrictlyGE 0 _ (by omega)).injective
  have hw (q : ℤ) : ∀ k, P k (W.X q) := H.injectives _ (I.obj.X q).2
  have hq := H.quasiIso_map (V := V) (W := W) i.hom hi hv hw
  let m := (HomotopyCategory.Plus.quotient _).map i
  have hm : IsIso (DerivedCategory.Plus.Qh.map m) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) m
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  let v := (L.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map m
  have hv' : IsIso v := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) _
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff ((L.mapHomologicalComplex _).map i.hom)).mpr hq
  let t := (DerivedCategory.Plus.Qh ⋙ L.rightDerivedFunctorPlus).map m
  have : IsIso t := L.rightDerivedFunctorPlus.map_isIso (DerivedCategory.Plus.Qh.map m)
  let b := L.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj
    ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))
  have : IsIso b := inferInstanceAs (IsIso (L.rightDerivedFunctorPlusUnit.app
    ((HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))))
  apply (isIso_comp_right_iff (comparison j F) t).mp
  change IsIso (L.rightDerivedFunctorPlusUnit.app _ ≫ _)
  rw [← L.rightDerivedFunctorPlusUnit.naturality m]
  exact inferInstanceAs (IsIso (v ≫ b))

end
end BinomialPowerSums.AffineDirectImage
