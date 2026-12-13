import BinomialPowerSums.HypercohomologyExact
import BinomialPowerSums.DivisorialOpenImage
import BinomialPowerSums.DivisorialGraded
import BinomialPowerSums.DivisorialCompactFiltration
import BinomialPowerSums.DivisorialWeightZero
import BinomialPowerSums.DivisorialGlobalComparison
import BinomialPowerSums.RelativeGeometricFiltration

/-! # Dévissage of logarithmic hypercohomology by the residue filtration

We use only the middle three terms of each long exact sequence, so the
cohomology of a filtered complex need not have the cohomology of the
graded complexes as its own associated graded. Under horizontality, each
Serre property passes from weight zero and the successive quotients to the
full logarithmic complex. The comparison with an actual open face supplies
the last isomorphism in this argument. -/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior
open PeriodSubquotient RelativeTopDeRham FaceStratumDeRham
noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- The map induced by a cochain map on hypercohomology. -/
abbrev hyperMap {X : TopCat.{u}} {F G : CochainComplex (AffineDirectImage.Sh K X) ℕ}
    (f : F ⟶ G) (q : ℤ) : hypercohomology F q ⟶ hypercohomology G q :=
  (HypercohomologyExact.derivedGroup (DerivedOpenDirectImage.sections K X) q).map f

/-- For a quasi-isomorphism this map is the forward arrow of the comparison. -/
theorem hyperMap_eq_hom {X : TopCat.{u}} {F G : CochainComplex (AffineDirectImage.Sh K X) ℕ}
    (f : F ⟶ G) [QuasiIso f] (q : ℤ) : hyperMap f q = (hypercohomologyIso f q).hom := rfl

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X) (q : ℤ)

/-- Inclusion of one pole weight into the next on hypercohomology. -/
abbrev stepMap (w : ℕ) : hypercohomology (weightComplex p U w) q ⟶
    hypercohomology (weightComplex p U (w+1)) q :=
  hyperMap (transition p U (Nat.le_succ w)) q

/-- Projection to the positive graded complex on hypercohomology. -/
abbrev gradeMap (w : ℕ) : hypercohomology (weightComplex p U (w+1)) q ⟶
    hypercohomology (gradedSheafComplex p U w) q :=
  hyperMap (gradeSequence p U w).g q

/-- The actual inclusion and projection give an exact pair on
hypercohomology. Neither map is required to be injective or surjective. -/
theorem gradeMap_exact (w : ℕ) :
    LinearMap.range (stepMap p U q w).hom = LinearMap.ker (gradeMap p U q w).hom := by
  obtain ⟨_, he⟩ := HypercohomologyExact.exact (DerivedOpenDirectImage.sections K (TopCat.of X))
    q (gradeSequence_shortExact p U w)
  exact he.moduleCat_range_eq_ker

/-- Inclusion of each weight into the whole logarithmic complex. -/
abbrev weightMap (w : ℕ) : hypercohomology (weightComplex p U w) q ⟶
    hypercohomology (logarithmicComplex p U) q :=
  hyperMap (weightToLog p U w) q

/-- The hypercohomology maps are compatible with the filtration. -/
theorem stepMap_weightMap (w : ℕ) :
    stepMap p U q w ≫ weightMap p U q (w+1) = weightMap p U q w := by
  unfold stepMap weightMap hyperMap
  rw [← Functor.map_comp, transition_weightToLog]

variable (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V))

/-- Weight zero of hypercohomology is computed by the ordinary de Rham
complex of the ambient scheme. -/
def regularHyperIso :
    hypercohomology (sheafDeRhamComplex p) q ≅ hypercohomology (weightComplex p U 0) q :=
  hypercohomologyIso (regularWeightZeroIso p U h).hom q

variable [Differential K]

/-- The precise horizontality conditions needed in a single degree, using
the maps of the actual filtered complexes. -/
structure HorizontalWeights
    (D : Connection K (hypercohomology (logarithmicComplex p U) q)) where
  weight : ∀ w, Connection K (hypercohomology (weightComplex p U w) q)
  grade : ∀ w, Connection K (hypercohomology (gradedSheafComplex p U w) q)
  step : ∀ w, (weight w).Horizontal (weight (w+1)) (stepMap p U q w).hom
  project : ∀ w, (weight (w+1)).Horizontal (grade w) (gradeMap p U q w).hom
  includeWeight : ∀ w, (weight w).Horizontal D (weightMap p U q w).hom

variable {p U q} {D : Connection K (hypercohomology (logarithmicComplex p U) q)}
variable (W : HorizontalWeights p U q D) {P : DifferentialProperty.{u,u} K}

theorem HorizontalWeights.weight_property (hP : SerreClosed P)
    (h₀ : P (W.weight 0)) (n : ℕ) (hg : ∀ w < n, P (W.grade w)) : P (W.weight n) := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    exact hP.of_exact _ _ _ _ _ (W.step n) (W.project n) (gradeMap_exact p U q n)
      (ih fun w hw => hg w (Nat.lt_succ_of_lt hw)) (hg n (Nat.lt_succ_self n))

include h in
/-- On a quasi-compact adapted compactification, a Serre property of the
ambient and positive graded connections passes to logarithmic cohomology. -/
theorem HorizontalWeights.log_property [CompactSpace X] (hP : SerreClosed P)
    (DR : Connection K (hypercohomology (sheafDeRhamComplex p) q))
    (hr : DR.Horizontal (W.weight 0) (regularHyperIso p U q h).hom.hom)
    (hR : P DR) (hg : ∀ w, P (W.grade w)) : P D := by
  obtain ⟨n, hn⟩ := exists_weightToLog_isIso p U h
  have := hn n le_rfl
  have h₀ := hP.equiv _ _ (regularHyperIso p U q h).toLinearEquiv hr hR
  exact hP.equiv _ _ (hypercohomologyIso (weightToLog p U n) q).toLinearEquiv (W.includeWeight n)
    (W.weight_property hP h₀ n (fun w _ => hg w))

section Face

variable [CharZero K] [IsSeparated p] {t c : ℕ}
    (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
    (j : Spec (.of (FaceRing B E)) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B E))))
    (hu : j.opensRange = U)

/-- The canonical open-face comparison in a compactification with the
specified open complement and an adapted affine cover. -/
def adaptedFaceHyperIso (n : ℤ) :
    hypercohomology (logarithmicComplex p U) n ≅
      AffineRegular.hypercohomology (stratumSheafComplex B E) n := by
  have h' := fullToPunctured_quasiIso p U h
  have : QuasiIso (fullToPunctured p j.opensRange) := hu.symm ▸ h'
  exact eqToIso (congrArg (fun V => hypercohomology (logarithmicComplex p V) n) hu.symm) ≪≫
    logarithmicFaceHyperIso p B E j hj n

/-- A horizontal identification of the graded terms suffices for the
Serre property of the actual open face in the period construction. -/
theorem HorizontalWeights.face_property [CompactSpace X] (hP : SerreClosed P)
    (DR : Connection K (hypercohomology (sheafDeRhamComplex p) q))
    (hr : DR.Horizontal (W.weight 0) (regularHyperIso p U q h).hom.hom)
    (DF : Connection K (AffineRegular.hypercohomology (stratumSheafComplex B E) q))
    (hf : D.Horizontal DF (adaptedFaceHyperIso h B E j hj hu q).hom.hom)
    (hR : P DR) (hg : ∀ w, P (W.grade w)) : P DF :=
  hP.equiv _ _ (adaptedFaceHyperIso h B E j hj hu q).toLinearEquiv hf
    (W.log_property h hP DR hr hR hg)

end Face
end
end BinomialPowerSums.DivisorialLog
