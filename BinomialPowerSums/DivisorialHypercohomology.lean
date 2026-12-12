import BinomialPowerSums.DivisorialLogLocalTerms
import BinomialPowerSums.DerivedOpenDirectImage
import BinomialPowerSums.AffineDirectImageComparison

/-! # Hypercohomology of logarithmic and punctured forms

A quasi-isomorphism of sheaf complexes gives a canonical isomorphism on
derived sections. For an open embedding whose ordinary direct image
computes the derived direct image of a given complex, this identifies
the hypercohomology of a model on the ambient space with that on the open.
We compare extension by zero in negative cochain degrees with termwise
direct image explicitly. -/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AffineDirectImage
noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

section Derived
variable {X Y : TopCat.{u}}

private abbrev loc (F : CochainComplex (Sh K X) ℕ) : DerivedCategory.Plus (Sh K X) :=
  DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (bounded F))

/-- Derived global sections of a nonnegative complex of vector sheaves. -/
abbrev derivedSections (F : CochainComplex (Sh K X) ℕ) :=
  (DerivedOpenDirectImage.sections K X).rightDerivedFunctorPlus.obj (loc F)

/-- The qth hypercohomology group of a nonnegative complex of vector sheaves. -/
abbrev hypercohomology (F : CochainComplex (Sh K X) ℕ) (q : ℤ) : ModuleCat.{u} K :=
  (DerivedCategory.homologyFunctor _ q).obj (derivedSections F).obj

/-- The induced isomorphism on derived sections of a quasi-isomorphism of
nonnegative complexes. Extension to negative degrees preserves the quasi-isomorphism. -/
def derivedSectionsIso {F G : CochainComplex (Sh K X) ℕ} (f : F ⟶ G) [hf : QuasiIso f] :
    derivedSections F ≅ derivedSections G := by
  let g : bounded F ⟶ bounded G :=
    ObjectProperty.homMk (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)
  let m : loc F ⟶ loc G := DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map g)
  have : IsIso m := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff g.hom).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr hf)
  exact (DerivedOpenDirectImage.sections K X).rightDerivedFunctorPlus.mapIso (asIso m)

/-- A quasi-isomorphism induces isomorphisms in every hypercohomological degree. -/
def hypercohomologyIso {F G : CochainComplex (Sh K X) ℕ} (f : F ⟶ G) [QuasiIso f] (q : ℤ) :
    hypercohomology F q ≅ hypercohomology G q :=
  (DerivedCategory.Plus.ι (C := ModuleCat.{u} K) ⋙ DerivedCategory.homologyFunctor _ q).mapIso
    (derivedSectionsIso f)

variable (j : X ⟶ Y) (F : CochainComplex (Sh K X) ℕ)

/-- The termwise direct image on nonnegative complexes. -/
abbrev directComplex :=
  ((DerivedOpenDirectImage.direct K j).mapHomologicalComplex (.up ℕ)).obj F

private abbrev emb := ComplexShape.embeddingUpNat

private def directExtendXIso (q : ℤ) :
    ((directComplex j F).extend emb).X q ≅ (DerivedOpenDirectImage.direct K j).obj ((F.extend emb).X q) :=
  match q with
  | .ofNat n =>
    (directComplex j F).extendXIso emb (i := n) rfl ≪≫
      (DerivedOpenDirectImage.direct K j).mapIso (F.extendXIso emb (i := n) rfl).symm
  | .negSucc n =>
    let h (i : ℕ) : emb.f i ≠ Int.negSucc n := by change (i : ℤ) ≠ _; omega
    ((directComplex j F).isZero_extend_X emb _ h).iso
      ((DerivedOpenDirectImage.direct K j).map_isZero (F.isZero_extend_X emb _ h))

private theorem direct_square {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {X Y X' Y' : C} {X'' Y'' : D} (a : X' ≅ X) (b : Y' ≅ Y)
    (a' : X'' ≅ G.obj X) (b' : Y'' ≅ G.obj Y) (f : X ⟶ Y) :
    (a'.hom ≫ G.map a.inv) ≫ G.map (a.hom ≫ f ≫ b.inv) =
      (a'.hom ≫ G.map f ≫ b'.inv) ≫ (b'.hom ≫ G.map b.inv) := by
  simp [Category.assoc]

/-- Applying direct image to a complex extended by zero gives the extension
by zero of the termwise direct image. -/
def directExtendIso :
    (directComplex j F).extend emb ≅
      ((DerivedOpenDirectImage.direct K j).mapHomologicalComplex (.up ℤ)).obj (F.extend emb) := by
  let L := DerivedOpenDirectImage.direct K j
  refine HomologicalComplex.Hom.isoOfComponents (directExtendXIso j F) ?_
  rintro i _ rfl
  cases i with
  | negSucc n =>
    apply ((directComplex j F).isZero_extend_X emb _ (fun i => by change (i : ℤ) ≠ _; omega)).eq_of_src
  | ofNat n =>
    change (((directComplex j F).extendXIso emb (i := n) rfl).hom ≫
      L.map (F.extendXIso emb (i := n) rfl).inv) ≫ L.map ((F.extend emb).d _ _) =
      ((directComplex j F).extend emb).d _ _ ≫
        (((directComplex j F).extendXIso emb (i := n+1) rfl).hom ≫
          L.map (F.extendXIso emb (i := n+1) rfl).inv)
    rw [F.extend_d_eq emb (i := n) (j := n+1) rfl rfl,
      (directComplex j F).extend_d_eq emb
        (i := n) (j := n+1) rfl rfl]
    exact direct_square L _ _ _ _ (F.d n (n+1))

/-- An ordinary direct image that represents the derived direct image
has the same derived global sections as the original complex. -/
def directSectionsIso (hj : Topology.IsOpenEmbedding j) [h : IsIso (comparison j F)] :
    derivedSections (directComplex j F) ≅ derivedSections F := by
  let L := DerivedOpenDirectImage.direct K j
  let S := (DerivedOpenDirectImage.sections K Y).rightDerivedFunctorPlus
  letI : L.PreservesInjectiveObjects := DerivedOpenDirectImage.direct_preserves_injectives K j hj
  let e : bounded (directComplex j F) ≅ L.mapCochainComplexPlus.obj (bounded F) :=
    ObjectProperty.isoMk _ (directExtendIso j F)
  exact (HomotopyCategory.Plus.quotient _ ⋙ DerivedCategory.Plus.Qh ⋙ S).mapIso e ≪≫
    S.mapIso (asIso (comparison j F)) ≪≫ DerivedOpenDirectImage.comparison K j (bounded F)

/-- The termwise direct image computes hypercohomology in all integer
degrees whenever its canonical comparison with derived image is invertible. -/
def directHypercohomologyIso (hj : Topology.IsOpenEmbedding j) [IsIso (comparison j F)] (q : ℤ) :
    hypercohomology (directComplex j F) q ≅ hypercohomology F q :=
  (DerivedCategory.Plus.ι (C := ModuleCat.{u} K) ⋙ DerivedCategory.homologyFunctor _ q).mapIso
    (directSectionsIso j F hj)

end Derived

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)

/-- Canonical comparison induced by the actual inclusion of logarithmic
forms into the ordinary punctured de Rham complex. -/
def fullToPuncturedHyperIso [QuasiIso (fullToPunctured p U)] (q : ℤ) :
    hypercohomology (logarithmicComplex p U) q ≅ hypercohomology (puncturedComplex p U) q :=
  hypercohomologyIso (fullToPunctured p U) q

end
end BinomialPowerSums.DivisorialLog
