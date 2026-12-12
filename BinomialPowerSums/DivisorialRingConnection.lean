import BinomialPowerSums.DivisorialRingHyperScalars
import BinomialPowerSums.DivisorialRingLeibniz
import BinomialPowerSums.KatzOdaConnection
import BinomialPowerSums.DivisorialRingNaturality

/-! # Connections on logarithmic hypercohomology in every weight

Each exact logarithmic Katz–Oda sequence defines a connection over
ℚ(z). Maps of sequences which arise from maps of relative complexes
over ℚ(z) induce horizontal morphisms. In particular this applies to
all inclusions of the pole filtration.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory TopologicalSpace UniversalExterior VectorSheafScalars
open RelativePeriodAlgebra PeriodSubquotient DerivedBoundary
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard rationalParameter

variable {X : TopCat.{0}} (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) (U : Opens X)
    (b : Option ℕ)

/-- Gauss–Manin differentiation for an exact logarithmic sequence. -/
def connectionOfExact (h : (sequence R U b).ShortExact) (q : ℤ) :
    Connection K (hypercohomology (sheafComplex R U b) q) :=
  ParameterCotangent.connectionOfScalarComparison (relativeHyperIso R U b q) (boundaryOfExact R U b h q)
    (fun a => scalarOnCohomology R U b a q) (relativeHyperIso_scalar R U b q)
    (fun a => boundaryOfExact_leibniz R U b h a q)

theorem connectionOfExact_apply (h : (sequence R U b).ShortExact) (q : ℤ)
    (x : hypercohomology (sheafComplex R U b) q) :
    (connectionOfExact R U b h q).deriv x =
      (relativeHyperIso R U b q).inv
        (boundaryOfExact R U b h q ((relativeHyperIso R U b q).hom x)) := rfl

section Naturality
variable {R U b} {R' : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K} {U' : Opens X} {c : Option ℕ}
    (h : (sequence R U b).ShortExact) (h' : (sequence R' U' c).ShortExact)
    (φ : sequence R U b ⟶ sequence R' U' c)
    (hφ : ∀ n, φ.τ₁.f (n+1) = φ.τ₃.f n)

include hφ in
/-- Naturality of the connecting map on the ℚ-linear relative terms. -/
theorem boundaryOfExact_naturality (q : ℤ) :
    boundaryOfExact R U b h q ≫ (hyperFunctor ℚ X q).map φ.τ₃ =
      (hyperFunctor ℚ X q).map φ.τ₃ ≫ boundaryOfExact R' U' c h' q :=
  HypercohomologyExact.boundary_naturality h h' φ (DerivedOpenDirectImage.sections ℚ X) q
    (shiftDelayIso (relative R U b)) (shiftDelayIso (relative R' U' c))
    (shiftDelayIso_naturality (X := relative R U b) (Y := relative R' U' c) φ.τ₁ φ.τ₃ hφ)

include hφ in
/-- Any morphism of the two logarithmic sequences compatible with
the ℚ(z)-linear map on cohomology is horizontal. -/
theorem connectionOfExact_horizontal (q : ℤ)
    (f : hypercohomology (sheafComplex R U b) q ⟶ hypercohomology (sheafComplex R' U' c) q)
    (hf : res.map f ≫ (relativeHyperIso R' U' c q).hom =
      (relativeHyperIso R U b q).hom ≫ (hyperFunctor ℚ X q).map φ.τ₃) :
    (connectionOfExact R U b h q).Horizontal (connectionOfExact R' U' c h' q) f.hom := by
  have hn := boundaryOfExact_naturality h h' φ hφ q
  have hc : ((relativeHyperIso R U b q).hom ≫ boundaryOfExact R U b h q ≫
        (relativeHyperIso R U b q).inv) ≫ res.map f = res.map f ≫
        (relativeHyperIso R' U' c q).hom ≫ boundaryOfExact R' U' c h' q ≫
          (relativeHyperIso R' U' c q).inv := by
    apply (cancel_mono (relativeHyperIso R' U' c q).hom).mp
    simp only [Category.assoc, hf, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, hn]
    rw [← Category.assoc (res.map f), hf, Category.assoc]
  exact fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) x

include hφ in
/-- For a presheaf map it suffices to identify its induced relative map. -/
theorem connectionOfExact_horizontal_map (q : ℤ) (f : complex R U b ⟶ complex R' U' c)
    (hf : φ.τ₃ = relativeMap f) :
    (connectionOfExact R U b h q).Horizontal (connectionOfExact R' U' c h' q)
      ((hyperFunctor K X q).map ((sh K X).map f)).hom := by
  apply connectionOfExact_horizontal h h' φ hφ
  rw [hf]
  exact relativeHyperIso_naturality q f
end Naturality

section Filtration
variable {b} {c : Option ℕ} (hbc : Below b c)

/-- Every inclusion of pole weights induces a horizontal map, including
the inclusion in the full logarithmic complex. -/
theorem increase_horizontal (h : (sequence R U b).ShortExact) (h' : (sequence R U c).ShortExact)
    (q : ℤ) :
    (connectionOfExact R U b h q).Horizontal (connectionOfExact R U c h' q)
      ((hyperFunctor K X q).map (sheafIncrease R U hbc)).hom :=
  connectionOfExact_horizontal_map h h' (sequenceIncrease R U hbc) (fun _ => rfl) q
    (increase R U hbc) (by
      apply HomologicalComplex.hom_ext
      intro n
      rw [relativeMap_f]
      rfl)

end Filtration

section Regular
open ParameterCotangent

/-- The relative model of the ring complex uses the same comparison
between restriction and sheafification as the regular model. -/
theorem relativeBaseIso_eq : relativeBaseIso R U b = relativeIso R U b := by
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro n
  change 𝟙 _ ≫ (relativeIso R U b).hom.f n = _
  rw [Category.id_comp]

/-- The inclusion from ordinary forms is compatible with restriction
of scalars on cohomology. -/
theorem relativeHyperIso_regular (q : ℤ) :
    res.map ((hyperFunctor K X q).map (regularHom R U b)) ≫ (relativeHyperIso R U b q).hom =
      (ParameterCotangent.relativeHyperIso R q).hom ≫
        (hyperFunctor ℚ X q).map (relativeRegular R U b) := by
  let f := regularHom R U b
  let e := relativeOverBaseIso (k := ℚ) R
  let e' := relativeIso R U b
  let H := hyperFunctor ℚ X q
  let i := restrictHyperIso ℚ K X q (fromAlgebraPresheaf R)
  let i' := restrictHyperIso ℚ K X q (sheafComplex R U b)
  have hi : res.map ((hyperFunctor K X q).map f) ≫ i'.hom =
      i.hom ≫ H.map ((restrictQ X).map f) :=
    (hypercohomologyRestriction ℚ K X q).hom.naturality f
  have hf : (restrictQ X).map f ≫ e'.inv = e.inv ≫ relativeRegular R U b := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, relativeRegular_iso,
      Iso.inv_hom_id_assoc]
  rw [relativeHyperIso_fac, relativeBaseIso_eq]
  change res.map ((hyperFunctor K X q).map f) ≫ i'.hom ≫ H.map e'.inv =
    (i.hom ≫ H.map e.inv) ≫ H.map (relativeRegular R U b)
  rw [← Category.assoc, hi, Category.assoc, Category.assoc, ← H.map_comp, ← H.map_comp, hf]

/-- Ordinary de Rham forms enter every logarithmic weight horizontally. -/
theorem regular_horizontal (hR : (katzOdaSequence R).ShortExact) (h : (sequence R U b).ShortExact)
    (q : ℤ) :
    (katzOdaConnectionOfExact hR q).Horizontal (connectionOfExact R U b h q)
      ((hyperFunctor K X q).map (regularHom R U b)).hom := by
  let i := ParameterCotangent.relativeHyperIso R q
  let j := relativeHyperIso R U b q
  let f := (hyperFunctor K X q).map (regularHom R U b)
  let g := (hyperFunctor ℚ X q).map (relativeRegular R U b)
  have hi : res.map f ≫ j.hom = i.hom ≫ g := relativeHyperIso_regular R U b q
  have hn : katzOdaBoundaryOfExact hR q ≫ g = g ≫ boundaryOfExact R U b h q :=
    HypercohomologyExact.boundary_naturality hR h (sequenceRegular R U b)
      (DerivedOpenDirectImage.sections ℚ X) q (shiftDelayIso (relativeOverBase (k := ℚ) R))
      (shiftDelayIso (relative R U b)) (delayMap_natural (relativeRegular R U b))
  have hc : (i.hom ≫ katzOdaBoundaryOfExact hR q ≫ i.inv) ≫ res.map f =
      res.map f ≫ j.hom ≫ boundaryOfExact R U b h q ≫ j.inv := by
    apply (cancel_mono j.hom).mp
    simp only [Category.assoc, hi, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, hn]
    rw [← Category.assoc (res.map f), hi, Category.assoc]
  exact fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) x

end Regular

/-- The connecting endomorphism on the complex obtained by restricting
scalars after sheafification. -/
def restrictedBoundaryOfExact (h : (sequence R U b).ShortExact) (q : ℤ) :
    let M := hypercohomology ((restrictQ X).obj (sheafComplex R U b)) q
    M ⟶ M :=
  (hyperFunctor ℚ X q).map (relativeIso R U b).inv ≫ boundaryOfExact R U b h q ≫
    (hyperFunctor ℚ X q).map (relativeIso R U b).hom

/-- Scalar restriction after sheafification also intertwines the
logarithmic connection with the connecting map. -/
theorem connectionOfExact_restricted (h : (sequence R U b).ShortExact) (q : ℤ)
    (x : hypercohomology (sheafComplex R U b) q) :
    (restrictHyperIso ℚ K X q (sheafComplex R U b)).hom ((connectionOfExact R U b h q).deriv x) =
      restrictedBoundaryOfExact R U b h q ((restrictHyperIso ℚ K X q (sheafComplex R U b)).hom x) := by
  let e := restrictHyperIso ℚ K X q (sheafComplex R U b)
  let f := relativeIso R U b
  let H := hyperFunctor ℚ X q
  have hf : relativeHyperIso R U b q = e ≪≫ H.mapIso f.symm := by
    apply Iso.ext
    rw [relativeHyperIso_fac, relativeBaseIso_eq]
    rfl
  rw [connectionOfExact_apply, hf]
  change ((e.hom ≫ H.map f.inv ≫ boundaryOfExact R U b h q ≫ H.map f.hom ≫ e.inv) ≫ e.hom) x =
    (e.hom ≫ H.map f.inv ≫ boundaryOfExact R U b h q ≫ H.map f.hom) x
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

end
end BinomialPowerSums.DivisorialLog.RingComplex
