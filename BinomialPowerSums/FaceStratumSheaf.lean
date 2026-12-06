import BinomialPowerSums.AffineHypercohomologyAll
import BinomialPowerSums.FaceStratumPullback
import BinomialPowerSums.FaceCohomologyComparison
import BinomialPowerSums.SplitLaurentDifferential

/-! # The absolute de Rham sheaf on the affine scheme of a closed face

The free coordinate differentials form a basis for the cotangent module of
the face ring. In this frame the de Rham sheaf consists of tuples of regular
functions indexed by tangential wedges. Its terms are acyclic on every
distinguished cover, and its global complex is the face complex occurring
in the relative Čech total.
-/

namespace BinomialPowerSums.AffineRegular

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open AffineCech AffineCechLifting RelativeTopDeRham

noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
set_option backward.isDefEq.respectTransparency false

/-- Absolute forms in a frame of d differentials: there are no boundary
conditions on the coefficient sections. -/
abbrev freeFormSheaf (K A : Type u) [Field K] [CommRing A] [Algebra K A] (d q : ℕ) :
    VectorSheaf K A :=
  formSheaf K (Fin.elim0 : Fin 0 → Fin d) (Fin.elim0 : Fin 0 → A) q

private theorem free_mem {d q : ℕ} {U : Opens (PrimeSpectrum.Top A)}
    (a : CoordinateForm d q (Sections U)) :
    a ∈ sectionModule K (Fin.elim0 : Fin 0 → Fin d) (Fin.elim0 : Fin 0 → A) q U := by
  intro p w j
  exact j.elim0

private theorem free_component_d {ι : Type u} (f : ι → A) {d q n : ℕ}
    (a : Row (freeFormSheaf K A d q) f n) (w : Fin q ↪o Fin d) (s : Fin (n+1) → ι) :
    (AffineCechLifting.differential (freeFormSheaf K A d q) f a s).1 w =
      sectionD f (fun z => (a z).1 w) s := by
  rw [sectionD_zsmul]
  change ((∑ i : Fin (n+1), (-1 : ℤ)^i.val • _) :
    sectionModule K (Fin.elim0 : Fin 0 → Fin d) (Fin.elim0 : Fin 0 → A) q _).1 w = _
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl

/-- A sheaf of free regular coefficient arrays has exact positive Čech rows
on all distinguished covers of all principal opens. -/
theorem freeFormSheaf_acyclic (d q : ℕ) :
    AcyclicOnPrincipalCovers (freeFormSheaf K A d q) := by
  intro b ι _ f cov n a ha
  let x (w : Fin q ↪o Fin d) : SectionCochain f (n+2) := fun s => (a s).1 w
  have hx (w) : sectionD f (x w) = 0 := by
    funext s
    rw [← free_component_d f a w s,ha]
    rfl
  choose v hv using fun w => principal_section_cocycle_is_boundary b f n cov (x w) (hx w)
  let y : Row (freeFormSheaf K A d q) f (n+1) := fun s => ⟨fun w => v w s,free_mem _⟩
  refine ⟨y, funext fun s => Subtype.ext (funext fun w => ?_)⟩
  rw [free_component_d]
  exact congrFun (hv w) s

end
end BinomialPowerSums.AffineRegular

namespace BinomialPowerSums.FaceStratumDeRham

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AffineRegular AffineCechLifting RelativeTopDeRham RelativePeriodAlgebra
open scoped Classical

noncomputable section
universe u
variable {K : Type u} [Field K] {t c : ℕ}
variable (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
set_option backward.isDefEq.respectTransparency false

/-- The surviving frame in its induced order. -/
abbrev frameDimension := Fintype.card (Directions (t := t) E)

def directionOrder : Fin (frameDimension (t := t) E) ≃o Directions (t := t) E :=
  Fintype.orderIsoFinOfCardEq _ rfl

def orderedWedges (k : ℕ) : (Fin k ↪o Fin (frameDimension (t := t) E)) ≃ TangentWedge (t := t) E k :=
  (OrderIso.orderEmbeddingCongr (OrderIso.refl _) (directionOrder E)).trans (tangentWedgeEquiv E k)

private abbrev orderedPartial (j : Fin (frameDimension (t := t) E)) := stratumPartial B E (directionOrder E j)

private theorem partial_commute (i j : Fin (frameDimension (t := t) E)) :
    Function.Commute (orderedPartial B E i) (orderedPartial B E j) := by
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact congrArg (Ideal.Quotient.mk (faceIdeal B E))
    (fiber_fiber_commute (polarPolynomial B) (finSumFinEquiv.symm (directionOrder E i).1)
      (finSumFinEquiv.symm (directionOrder E j).1) a)

private abbrev normal := (Fin.elim0 : Fin 0 → Fin (frameDimension (t := t) E))
private abbrev noFace := (Fin.elim0 : Fin 0 → FaceRing B E)
private theorem tangent (i) (j : Fin 0) : i ≠ normal (t := t) E j → orderedPartial B E i (noFace B E j) = 0 :=
  j.elim0

/-- The cochain complex on the coordinate ring of this individual affine face. -/
def stratumComplex : CochainComplex (ModuleCat.{u} K) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of K (Form B E k)) (fun k => ModuleCat.ofHom (d B E k))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun a => d_squared B E a))

/-- Absolute regular forms on the spectrum of the actual quotient ring
defining the face. -/
def stratumSheafComplex : CochainComplex (VectorSheaf K (FaceRing B E)) ℕ :=
  sheafComplex (orderedPartial B E) (partial_commute B E) (normal (t := t) E) (noFace B E) (tangent B E)

/-- In each degree the face cochains form an acyclic sheaf on principal covers. -/
theorem stratumSheafTerm_acyclic (q : ℕ) :
    AcyclicOnPrincipalCovers ((stratumSheafComplex B E).X q) :=
  freeFormSheaf_acyclic _ _

/-- Reindex the actual face coefficients by the increasing free directions. -/
def orderedForms (q : ℕ) :
    Form B E q ≃ₗ[K] relativeCoordinateForms K (normal (t := t) E) (noFace B E) q where
  toFun a := ⟨fun v => a (orderedWedges E q v), fun _ j => j.elim0⟩
  invFun w v := w.1 ((orderedWedges E q).symm v)
  left_inv a := funext fun v => congrArg a ((orderedWedges E q).apply_symm_apply v)
  right_inv w := Subtype.ext <| funext fun v => congrArg w.1 ((orderedWedges E q).symm_apply_apply v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem orderedForms_d (q : ℕ) (a : Form B E q) :
    orderedForms B E (q+1) (d B E q a) =
      relativeCoordinateD (orderedPartial B E) (normal (t := t) E) _ (tangent B E) q (orderedForms B E q a) := by
  apply Subtype.ext
  funext w
  rfl

/-- Global sections recover the face complex in the closed-face total. -/
def stratumGlobalComplexIso :
    stratumComplex B E ≅ ((globalSectionsFunctor K (FaceRing B E)).mapHomologicalComplex (.up ℕ)).obj
      (stratumSheafComplex B E) := by
  let e : stratumComplex B E ≅ algebraComplex (orderedPartial B E) (partial_commute B E)
      (normal (t := t) E) (noFace B E) (tangent B E) := by
    refine HomologicalComplex.Hom.isoOfComponents (fun q => (orderedForms B E q).toModuleIso) ?_
    rintro i j rfl
    simp only [stratumComplex, algebraComplex, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (orderedForms_d B E i))
  exact e ≪≫ globalComplexIso (orderedPartial B E) (partial_commute B E) _ _ _


/-- The canonical comparison to derived global sections on the scheme of
the face, including the empty stratum. -/
theorem isIso_stratumDerivedSections :
    IsIso (derivedSectionsComparison (stratumSheafComplex B E)) :=
  isIso_derivedSectionsComparison_of_principal_acyclic _ (stratumSheafTerm_acyclic B E)

/-- The cohomology of the face column is canonically the hypercohomology
of the complex of regular differential forms on its own spectrum. -/
def stratumHypercohomologyIso (q : ℕ) :
    (stratumComplex B E).homology q ≅ hypercohomology (stratumSheafComplex B E) q := by
  let F := stratumSheafComplex B E
  let := isIso_comparisonOnCohomology_of_principal_acyclic F (stratumSheafTerm_acyclic B E) (q : ℤ)
  exact (HomologicalComplex.homologyFunctor _ (.up ℕ) q).mapIso (stratumGlobalComplexIso B E) ≪≫
    (ordinarySectionsCohomologyIso F q).symm ≪≫ asIso (comparisonOnCohomology F q)

section Kaehler

open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped KaehlerDifferential ExteriorAlgebra

private abbrev basicRing (b : FaceRing B E) := Sections (PrimeSpectrum.basicOpen b)
private instance (b : FaceRing B E) : IsScalarTower K (FaceRing B E) (basicRing B E b) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := FaceRing B E) (A := basicRing B E b) fun _ => rfl
private instance (b : FaceRing B E) : Algebra.FormallyEtale (FaceRing B E) (basicRing B E b) :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers b)

/-- Absolute Kähler differentials of the ring of regular sections on a
distinguished open of the stratum have the surviving coordinate basis. -/
def basicCotangentBasis (b : FaceRing B E) :
    Module.Basis (Fin (frameDimension (t := t) E)) (basicRing B E b) Ω[basicRing B E b⁄K] :=
  ((((stratumCotangentBasis B E).reindex (directionOrder E).symm.toEquiv).baseChange (basicRing B E b)).map
    (tensorKaehlerEquivOfFormallyEtale K (FaceRing B E) (basicRing B E b)))

theorem basicCotangentBasis_apply (b : FaceRing B E) (i : Fin (frameDimension (t := t) E)) :
    basicCotangentBasis B E b i = D K (basicRing B E b)
      (algebraMap (FaceRing B E) _ (stratumCoordinate B E (directionOrder E i).1)) := by
  rw [basicCotangentBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    Module.Basis.reindex_apply, stratumCotangentBasis_apply]
  apply (tensorKaehlerEquivOfFormallyEtale K (FaceRing B E) (basicRing B E b)).symm.injective
  rw [LinearEquiv.symm_apply_apply, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  rfl

private theorem basicFrameDerivative (b : FaceRing B E) (i : Fin (frameDimension (t := t) E)) :
    frameDerivative (basicCotangentBasis B E b) i =
      sectionDerivationOver (orderedPartial B E i) (PrimeSpectrum.basicOpen b) := by
  let δ := sectionDerivationOver (orderedPartial B E i) (PrimeSpectrum.basicOpen b)
  have h : (basicCotangentBasis B E b).coord i = δ.liftKaehlerDifferential := by
    apply (basicCotangentBasis B E b).ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, basicCotangentBasis_apply,
      Derivation.liftKaehlerDifferential_comp_D, show δ = _ from rfl, sectionDerivationOver_algebraMap,
      stratumPartial_coordinate]
    by_cases he : i = j
    · subst j
      simp
    · simp [he]
  apply Derivation.ext
  intro a
  change (basicCotangentBasis B E b).coord i (D K _ a) = δ a
  rw [h, Derivation.liftKaehlerDifferential_comp_D]

/-- The Kähler frame on a distinguished open has commuting dual derivations. -/
theorem basicFrame_commutes (b : FaceRing B E) (i j : Fin (frameDimension (t := t) E)) :
    Function.Commute (frameDerivative (basicCotangentBasis B E b) i) (frameDerivative (basicCotangentBasis B E b) j) := by
  rw [basicFrameDerivative,basicFrameDerivative]
  exact sectionDerivationOver_commute _ _ (partial_commute B E i j) _

private def freeSectionEquiv (q : ℕ) (U : TopologicalSpace.Opens (PrimeSpectrum.Top (FaceRing B E))) :
    CoordinateForm (frameDimension (t := t) E) q (Sections U) ≃ₗ[K]
      sectionModule K (normal (t := t) E) (noFace B E) q U where
  toFun a := ⟨a,fun _ _ j => j.elim0⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Sections on each basic open identify with actual exterior powers of the
universal Kähler differential module of its ring of regular functions. -/
def basicKaehlerForms (b : FaceRing B E) (q : ℕ) :
    (⋀[basicRing B E b]^q Ω[basicRing B E b⁄K]) ≃ₗ[K]
      ((stratumSheafComplex B E).X q).obj.obj (op (PrimeSpectrum.basicOpen b)) :=
  ((formCoordinates (basicCotangentBasis B E b) q).restrictScalars K).trans
    (freeSectionEquiv B E q _)

/-- In the Kähler coordinates on a principal open, the sheaf differential
is the exterior derivative for the closed coordinate coframe. -/
theorem basicKaehlerForms_d (b : FaceRing B E) (q : ℕ) (a : ⋀[basicRing B E b]^q Ω[basicRing B E b⁄K]) :
    basicKaehlerForms B E b (q+1) (frameExteriorD (basicCotangentBasis B E b) q a) =
      (((stratumSheafComplex B E).d q (q+1)).hom.app (op (PrimeSpectrum.basicOpen b)))
        (basicKaehlerForms B E b q a) := by
  simp only [stratumSheafComplex,sheafComplex,CochainComplex.of_d]
  apply Subtype.ext
  change formCoordinates _ _ (frameExteriorD _ _ a) =
    coordinateD (fun i => sectionDerivationOver (orderedPartial B E i) (PrimeSpectrum.basicOpen b))
      (formCoordinates _ _ a)
  have h : frameDerivative (basicCotangentBasis B E b) =
      (fun i => sectionDerivationOver (orderedPartial B E i) (PrimeSpectrum.basicOpen b)) :=
    funext (basicFrameDerivative B E b)
  calc
    _ = coordinateD (frameDerivative (basicCotangentBasis B E b)) (formCoordinates _ _ a) :=
      (formCoordinates _ _).apply_symm_apply _
    _ = _ := congrArg (fun D => coordinateD D (formCoordinates _ _ a)) h

end Kaehler

section Parameter

open PeriodSubquotient
open scoped Differential
variable [Differential K]
attribute [local instance 2000] Ring.toIntAlgebra

theorem faceDerivative_base (z : K) :
    faceDerivative B E (algebraMap K (FaceRing B E) z) = algebraMap K _ z′ := by
  change Ideal.Quotient.mk (faceIdeal B E) (parameterDerivative _ (algebraMap K (OpenRing B) z)) = _
  rw [parameter_algebraMap]
  rfl

private theorem parameter_partial (i : Fin (frameDimension (t := t) E)) :
    Function.Commute (faceDerivative B E) (orderedPartial B E i) := by
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact congrArg (Ideal.Quotient.mk (faceIdeal B E))
    (parameter_fiber_commute (polarPolynomial B) (finSumFinEquiv.symm (directionOrder E i).1) a)

/-- The regular parameter lift commutes with the spatial derivatives on
all distinguished opens of the face. -/
theorem basicParameter_commutes (b : FaceRing B E) (i : Fin (frameDimension (t := t) E)) :
    Function.Commute (sectionDerivation (faceDerivative B E) (PrimeSpectrum.basicOpen b))
      (ProductLogResidue.SplitLaurent.frameDerivative (basicCotangentBasis B E b) i) := by
  rw [basicFrameDerivative]
  exact sectionDerivation_commute _ ((orderedPartial B E i).restrictScalars ℤ) (parameter_partial B E i) _

/-- The lift of the parameter derivative acts on ordinary form sections on
every open of the face scheme. -/
def stratumSectionConnection (q : ℕ)
    (U : TopologicalSpace.Opens (PrimeSpectrum.Top (FaceRing B E))) :
    Connection K (((stratumSheafComplex B E).X q).obj.obj (op U)) :=
  sectionConnection (faceDerivative B E) (normal (t := t) E) (noFace B E)
    (faceDerivative_base B E) (fun j => j.elim0) q U

/-- Open restriction commutes with the lift of the parameter derivation. -/
theorem stratumSectionConnection_restrict (q : ℕ)
    {U V : TopologicalSpace.Opens (PrimeSpectrum.Top (FaceRing B E))} (i : V ⟶ U) :
    (stratumSectionConnection B E q U).Horizontal (stratumSectionConnection B E q V)
      ((((stratumSheafComplex B E).X q).obj.map i.op).hom) :=
  sectionConnection_restrict (faceDerivative B E) _ _ (faceDerivative_base B E)
    (fun j => j.elim0) q i

/-- Exterior differentiation in sections of the face sheaf is horizontal. -/
theorem stratumSectionConnection_d (q : ℕ)
    (U : TopologicalSpace.Opens (PrimeSpectrum.Top (FaceRing B E))) :
    (stratumSectionConnection B E q U).Horizontal (stratumSectionConnection B E (q+1) U)
      ((((stratumSheafComplex B E).d q (q+1)).hom.app (op U)).hom) := by
  simp only [stratumSheafComplex, sheafComplex, CochainComplex.of_d]
  exact sectionConnection_differential (faceDerivative B E) _ _ (faceDerivative_base B E)
    (fun j => j.elim0) _ (parameter_partial B E) _ q _

/-- The comparison on actual global sections of each face preserves the
parameter connection used by the closed-face total. -/
theorem stratumGlobalComplexIso_horizontal (q : ℕ) :
    (connection B E q).Horizontal (stratumSectionConnection B E q ⊤)
      (((stratumGlobalComplexIso B E).hom.f q).hom) := by
  intro a
  apply Subtype.ext
  funext w
  exact (sectionDerivation_algebraMap (faceDerivative B E) ⊤ (a (orderedWedges E q w))).symm

end Parameter

end
end BinomialPowerSums.FaceStratumDeRham
