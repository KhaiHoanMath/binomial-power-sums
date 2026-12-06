import BinomialPowerSums.FaceStratumHypercohomology
import BinomialPowerSums.FaceStratumLieDerivative
import BinomialPowerSums.AffineKatzOda

/-! # The absolute differential and the connection on an affine face

Over Q(z), the action of the parameter connection on face hypercohomology
is computed by the Katz–Oda rule. Lift a closed relative form to a form over
Q, apply the absolute exterior differential, and take its dz coefficient.
An arbitrary absolute lift gives the same class. The exact correction is
the differential of the dz coefficient of the lift itself.
-/

namespace BinomialPowerSums.FaceStratumDeRham
open CategoryTheory Opposite AlgebraicGeometry AffineRegular RelativeTopDeRham KaehlerDifferential
open ParameterCotangent RelativePeriodAlgebra ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
attribute [local instance 2500] AffineKatzOda.rationalTower
local notation "K" => RatFunc ℚ
variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

private abbrev S (b : FaceRing B E) := Sections (PrimeSpectrum.basicOpen b)
private abbrev Dₜ (b : FaceRing B E) := sectionDerivation (faceDerivative B E) (PrimeSpectrum.basicOpen b)
private abbrev cot (b : FaceRing B E) := basicCotangentBasis B E b
private instance (b : FaceRing B E) : Algebra ℚ (S B E b) :=
  ((algebraMap K (S B E b)).comp (algebraMap ℚ K)).toAlgebra

private theorem base_rule (b : FaceRing B E) (k : K) :
    Dₜ B E b (algebraMap K (S B E b) k) = algebraMap K (S B E b) (rationalParameter.deriv k) := by
  exact (sectionDerivation_algebraMap (faceDerivative B E) (PrimeSpectrum.basicOpen b)
    (algebraMap K (FaceRing B E) k)).trans
    (congrArg (algebraMap (FaceRing B E) (S B E b)) (faceDerivative_base B E k))

/-- The absolute frame with dz first and the lifted tangential frame after it. -/
def stratumAbsoluteFrame (b : FaceRing B E) := absoluteFrame (Dₜ B E b) (base_rule B E b) (cot B E b)

/-- On every distinguished open the absolute de Rham differential can be
computed with this commuting frame. -/
theorem stratumAbsoluteFrame_commutes (b : FaceRing B E) :
    ∀ i j, Function.Commute (frameDerivative (stratumAbsoluteFrame B E b) i)
      (frameDerivative (stratumAbsoluteFrame B E b) j) :=
  absoluteFrame_commute _ _ _ (basicParameter_commutes B E b) (basicFrame_commutes B E b)

/-- The dz coefficient obtained from the canonical absolute lift computes
the actual sheaf connection on each basic open. -/
theorem stratumBasic_katzOda (b : FaceRing B E) (q : ℕ) (x : ⋀[S B E b]^q Ω[S B E b⁄K]) :
    basicKaehlerForms B E b q (parameterCoefficient (Dₜ B E b) (base_rule B E b) (cot B E b)
      (frameExteriorD (stratumAbsoluteFrame B E b) q (liftForm (Dₜ B E b) (base_rule B E b) (cot B E b) x))) =
    (stratumSectionConnection B E q (PrimeSpectrum.basicOpen b)).deriv (basicKaehlerForms B E b q x) := by
  exact (congrArg (basicKaehlerForms B E b q)
    (katzOda_liftForm (Dₜ B E b) (base_rule B E b) (cot B E b) x)).trans
    (basicKaehlerForms_parameter B E b q x)

private abbrev oneRing := S B E 1
private abbrev oneIncl := (eqToIso (PrimeSpectrum.basicOpen_one (R := FaceRing B E)).symm)
private abbrev sheafD (i : ℕ) := (((stratumSheafComplex B E).d i (i+1)).hom.app (op ⊤)).hom

/-- Kähler forms of the whole face identified with the actual global sections
of the complex, using the equality D(1) = Spec A. -/
def globalKaehlerForms (q : ℕ) : (⋀[oneRing B E]^q Ω[oneRing B E⁄K]) ≃ₗ[K]
    ((stratumSheafComplex B E).X q).obj.obj (op ⊤) :=
  (basicKaehlerForms B E 1 q).trans ((((stratumSheafComplex B E).X q).obj.mapIso (oneIncl B E).op).toLinearEquiv)

private theorem globalKaehlerForms_d (q : ℕ) (x : ⋀[oneRing B E]^q Ω[oneRing B E⁄K]) :
    globalKaehlerForms B E (q+1) (frameExteriorD (cot B E 1) q x) = sheafD B E q (globalKaehlerForms B E q x) := by
  let g := (stratumSheafComplex B E).d q (q+1)
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (g.hom.naturality ((oneIncl B E).hom.op)))
    (basicKaehlerForms B E 1 q x)
  exact (congrArg (((stratumSheafComplex B E).X (q+1)).obj.map (oneIncl B E).hom.op)
    (basicKaehlerForms_d B E 1 q x)).trans h.symm

private theorem globalKaehlerForms_parameter (q : ℕ) (x : ⋀[oneRing B E]^q Ω[oneRing B E⁄K]) :
    globalKaehlerForms B E q (parameterAction (Dₜ B E 1) (cot B E 1) x) =
      (stratumSectionConnection B E q ⊤).deriv (globalKaehlerForms B E q x) :=
  (congrArg (((stratumSheafComplex B E).X q).obj.map (oneIncl B E).hom.op)
    (basicKaehlerForms_parameter B E 1 q x)).trans
    (stratumSectionConnection_restrict B E q (oneIncl B E).hom _)

/-- For *any* absolute lift of a global closed form in positive degree,
the dz coefficient of its absolute derivative represents the derivative
of the class in the genuine derived sheaf cohomology of the face. -/
theorem stratumHyperConnection_katzOda (q : ℕ) (w : ⋀[oneRing B E]^(q+1) Ω[oneRing B E⁄ℚ])
    (hw : sheafD B E (q+1) (globalKaehlerForms B E (q+1)
      (exteriorPower.map (q+1) (KaehlerDifferential.map ℚ K (oneRing B E) (oneRing B E)) w)) = 0) :
    let x := globalKaehlerForms B E (q+1) (exteriorPower.map (q+1) (KaehlerDifferential.map ℚ K (oneRing B E) (oneRing B E)) w)
    let y := globalKaehlerForms B E (q+1) (parameterCoefficient (Dₜ B E 1) (base_rule B E 1) (cot B E 1)
      (frameExteriorD (stratumAbsoluteFrame B E 1) (q+1) w))
    ∃ hy : y ∈ LinearMap.ker (sheafD B E (q+1)),
      (stratumHyperConnection B E (q+1)).deriv (stratumGlobalCycleClass B E q ⟨x,hw⟩) =
        stratumGlobalCycleClass B E q ⟨y,hy⟩ := by
  let P := Dₜ B E 1
  let e := cot B E 1
  let g := globalKaehlerForms B E (q+1)
  let u := exteriorPower.map (q+1) (KaehlerDifferential.map ℚ K (oneRing B E) (oneRing B E)) w
  let v := parameterCoefficient P (base_rule B E 1) e w
  let y := g (parameterCoefficient P (base_rule B E 1) e (frameExteriorD (stratumAbsoluteFrame B E 1) (q+1) w))
  have h : y = g (parameterAction P e u) - g (frameExteriorD e q v) :=
    (congrArg g (katzOda_any_lift P (base_rule B E 1) e w)).trans (map_sub g _ _)
  have he := (globalKaehlerForms_parameter B E (q+1) u).symm.trans (eq_sub_iff_add_eq.mp h).symm
  exact stratumGlobalCycleClass_of_boundary B E q ⟨g u,hw⟩ y (globalKaehlerForms B E q v)
    (he.trans (congrArg (y + ·) (globalKaehlerForms_d B E q v)))

/-- In degree zero the dz coefficient computes the induced action on
closed regular functions. -/
theorem stratumHyperConnection_zero_katzOda (v : ⋀[oneRing B E]^0 Ω[oneRing B E⁄K])
    (hv : sheafD B E 0 (globalKaehlerForms B E 0 v) = 0) :
    let y := globalKaehlerForms B E 0 (parameterCoefficient (Dₜ B E 1) (base_rule B E 1) (cot B E 1)
      (frameExteriorD (stratumAbsoluteFrame B E 1) 0 (liftForm (Dₜ B E 1) (base_rule B E 1) (cot B E 1) v)))
    ∃ hy : y ∈ LinearMap.ker (sheafD B E 0),
      (stratumHyperConnection B E 0).deriv (stratumGlobalZeroClass B E ⟨globalKaehlerForms B E 0 v,hv⟩) =
        stratumGlobalZeroClass B E ⟨y,hy⟩ := by
  let e := cot B E 1
  let P := Dₜ B E 1
  let g := globalKaehlerForms B E 0
  let y := g (parameterCoefficient P (base_rule B E 1) e
    (frameExteriorD (stratumAbsoluteFrame B E 1) 0 (liftForm P (base_rule B E 1) e v)))
  have hy : y = (stratumSectionConnection B E 0 ⊤).deriv (g v) :=
    (congrArg g (katzOda_liftForm P (base_rule B E 1) e v)).trans (globalKaehlerForms_parameter B E 0 v)
  have hc : (stratumSectionConnection B E 0 ⊤).deriv (g v) ∈ LinearMap.ker (sheafD B E 0) :=
    (stratumSectionConnection_d B E 0 ⊤).ker_stable (g v) hv
  have hcy : y ∈ LinearMap.ker (sheafD B E 0) := (congrArg (fun z => z ∈ LinearMap.ker (sheafD B E 0)) hy).mpr hc
  exact ⟨hcy,(stratumGlobalZeroClass_parameter B E ⟨g v,hv⟩).trans
    (congrArg (stratumGlobalZeroClass B E) (Subtype.ext hy.symm))⟩

end
end BinomialPowerSums.FaceStratumDeRham
