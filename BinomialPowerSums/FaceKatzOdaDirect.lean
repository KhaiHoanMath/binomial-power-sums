import BinomialPowerSums.KatzOdaAffineSplitting
import BinomialPowerSums.KatzOdaPresheafIso
import BinomialPowerSums.FaceStratumExtension
import BinomialPowerSums.DerivedOpenDirectImage

/-! # Exactness of the direct image of the affine face sequence

The regular parameter lift splits the Katz–Oda projection in each degree.
Every additive functor preserves the resulting short exact sequence of
complexes. In particular the ordinary direct image along a map into a
compactification preserves this sequence, even though that functor need
not be exact on all vector sheaves. -/

namespace BinomialPowerSums.FaceStratumDeRham
open CategoryTheory AlgebraicGeometry RelativeTopDeRham UniversalExterior
open ParameterCotangent RelativePeriodAlgebra DerivedOpenDirectImage
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Every affine face is smooth over the field, including the empty
intersections obtained by specifying both endpoints in one direction. -/
theorem smooth_faceStructure {k : Type*} [Field k] {t c : ℕ}
    (B : MvPolynomial (Index t c) k) (E : Set (Fin c × Bool)) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (FaceRing B E)))) := by
  classical
  by_cases h : ∃ j, (j,false) ∈ E ∧ (j,true) ∈ E
  · obtain ⟨_, h₀, h₁⟩ := h
    have := FaceStratumExtension.subsingleton_face_conflict B h₀ h₁
    apply (Smooth.iff_forall_exists_isStandardSmooth _).mpr
    exact fun x => IsEmpty.elim (inferInstanceAs (IsEmpty (PrimeSpectrum (FaceRing B E)))) x
  · let s (j : Fin c) := if (j,false) ∈ E then some false else if (j,true) ∈ E then some true else none
    have hs : selectedFaces s = E := by
      ext ⟨j,b⟩
      change s j = some b ↔ _
      cases b <;> by_cases hf : (j,false) ∈ E <;> by_cases ht : (j,true) ∈ E <;>
        simp [s,hf,ht]
      exact h ⟨j,hf,ht⟩
    rw [← hs, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (smooth_faceStratum B s)

local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter smooth_faceStructure
variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))

private abbrev A := FaceRing B E
private abbrev T := PrimeSpectrum.Top (A B E)
private abbrev V := affineAlgebras K (A B E)
private abbrev p := Spec.map (CommRingCat.ofHom (algebraMap K (A B E)))

/-- The Katz–Oda sequence built on the ordinary algebras of regular
functions is exact on every affine face. -/
theorem faceKatzOda_shortExact : (katzOdaSequence (V B E)).ShortExact :=
  ShortComplex.shortExact_of_iso (katzOdaSequenceIso (affineAlgebrasIso K (A B E)))
    (katzOdaSequence_shortExact (p B E))

/-- The parameter lift furnishes an actual splitting on sheaves in every
degree. -/
def faceKatzOdaSplitting (n : ℕ) :
    ((katzOdaSequence (V B E)).map (HomologicalComplex.eval _ _ n)).Splitting := by
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (faceKatzOda_shortExact B E) n
  exact ShortComplex.Splitting.ofExactOfSection _ h.exact
    (sectionLift _ (faceDerivative_base B E) n) (sectionLift_proj _ (faceDerivative_base B E) n) h.mono_f

/-- The Katz–Oda sequence of the structure morphism remains exact after
applying any additive functor to each term. -/
theorem faceKatzOda_map_shortExact {D : Type*} [Category* D] [Abelian D]
    (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (T B E) ⥤ D) [F.Additive] :
    ((katzOdaSequence (SchemeForms.regularAlgebras (p B E))).map
      (F.mapHomologicalComplex (.up ℕ))).ShortExact := by
  let e := katzOdaSequenceIso (affineAlgebrasIso K (A B E))
  apply ShortComplex.shortExact_of_iso ((F.mapHomologicalComplex (.up ℕ)).mapShortComplex.mapIso e.symm)
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ((faceKatzOdaSplitting B E n).map F).shortExact

private theorem direct_eq_shortExact {X : Scheme} (j : Spec (.of (A B E)) ⟶ X)
    (π : Spec (.of (A B E)) ⟶ Spec (.of K)) (hπ : π = p B E) :
    ((katzOdaSequence (SchemeForms.regularAlgebras π)).map
      ((direct ℚ j.base).mapHomologicalComplex (.up ℕ))).ShortExact := by
  subst π
  exact faceKatzOda_map_shortExact B E (direct ℚ j.base)

/-- Ordinary direct image of the actual Katz–Oda sequence along a map
of the affine face over the base is short exact. -/
theorem faceKatzOda_direct_shortExact {X : Scheme} (π : X ⟶ Spec (.of K))
    (j : Spec (.of (A B E)) ⟶ X) (h : j ≫ π = p B E) :
    ((katzOdaSequence (SchemeForms.regularAlgebras (j ≫ π))).map
      ((direct ℚ j.base).mapHomologicalComplex (.up ℕ))).ShortExact :=
  direct_eq_shortExact B E j (j ≫ π) h

end
end BinomialPowerSums.FaceStratumDeRham
