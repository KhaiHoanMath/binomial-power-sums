import BoundaryStrata.ResolvedOrigin
import BoundaryStrata.PeriodOpen
import BinomialPowerSums.DivisorialMiddleDegree

/-! # Degree-sensitive constituents on the actual resolved boundary

The resolution, its global component labels, its smooth proper
intersections, and the horizontal comparison with the original affine
face are those already constructed in `ResolvedOpen`. We now retain the
cohomological degrees in that comparison.

A simple constituent of degree `q` on the face occurs either in degree
`q` on the resolved proper compactification or in a smaller nonnegative
degree on one of its actual boundary intersections. In particular, a
constituent excluded from all lower smooth degrees lifts to the same
degree on this proper compactification, without an assumed residue tower.
-/

namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory DivisorialLog RelativeTopDeRham
open ParameterCotangent PeriodSubquotient RelativePeriodAlgebra FaceStratumDeRham
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

variable {V X : Scheme} {j : V ⟶ X} [IsOpenImmersion j] {f : X ⟶ Spec (.of K)}
  {A : Type} [AddCommGroup A] [Module K A] {G : Connection K A}

/-- Degree-sensitive extraction using the actual boundary of the
resolution and its own global component set. -/
theorem simple_log_constituent (R : ResolvedOpen j f) (q : ℕ) (hG : G.Simple)
    (hl : G.IsSubquotientOf
      (logConnection R.toBase R.boundary.support.compl R.adapted_cover (q : ℤ))) :
    G.IsSubquotientOf (@gaussManinConnection _ R.toBase R.smooth (q : ℤ)) ∨
      ∃ (w : ℕ), w < q ∧ ∃ T : Labels R.boundary.support.genericPoints (w+1),
        G.IsSubquotientOf (@gaussManinConnection _
          ((stratumIdeal R.components T.1).subschemeι ≫ R.toBase)
          (R.smooth_proper_stratum T.1).1 ((q : ℤ)-(w+1:ℕ))) := by
  have : Smooth R.toBase := R.smooth
  have : IsProper R.toBase := R.proper
  have : IsNoetherian R.sequence.last := R.toBase.isNoetherian_of_field
  have := R.finite_components
  let _ := R.componentOrder
  exact DivisorialLog.simple_log_constituent_nonnegative R.toBase
    R.boundary.support.compl R.components R.component_cover R.adapted_cover
    R.smooth_proper_stratum q hG hl

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
    {i : Spec (.of (FaceRing B E)) ⟶ X} [IsOpenImmersion i]
    (R : ResolvedOpen i f)
    (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B E))))

include R hi

/-- A simple constituent of the original affine face is a constituent of
the actual logarithmic connection on its resolution. -/
theorem simple_face_in_log (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (stratumHyperConnection B E q)) :
    G.IsSubquotientOf
      (logConnection R.toBase R.boundary.support.compl R.adapted_cover (q : ℤ)) := by
  by_contra hl
  have : IsProper R.toBase := R.proper
  have : Smooth R.toBase := R.smooth
  have hi' := R.openMap_over.trans hi
  let e := openFaceComplexIso R.toBase B E R.openMap hi'
  have hP := hG.exclusion_serreClosed
  suffices hn : ¬ G.IsSubquotientOf (stratumHyperConnection B E q) from hn hf
  refine hP.equiv (gaussManinConnection (R.openMap ≫ R.toBase) q) _
    (hypercohomologyIso e.hom q).toLinearEquiv
    (openFaceComplexIso_horizontal B E R.toBase R.openMap hi' q) ?_
  have hU := R.adapted_cover
  rw [← R.openMap_range] at hU
  refine RingComplex.open_property R.toBase q B E R.openMap hi' hU hP ?_
  revert hU
  rw [R.openMap_range]
  intro hU
  exact hl

/-- A constituent of the original face either occurs in the same degree
on the proper resolution, or in a specified lower degree on one of its
smooth proper boundary intersections. -/
theorem simple_face_constituent (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (stratumHyperConnection B E q)) :
    G.IsSubquotientOf (@gaussManinConnection _ R.toBase R.smooth (q : ℤ)) ∨
      ∃ (w : ℕ), w < q ∧ ∃ T : Labels R.boundary.support.genericPoints (w+1),
        G.IsSubquotientOf (@gaussManinConnection _
          ((stratumIdeal R.components T.1).subschemeι ≫ R.toBase)
          (R.smooth_proper_stratum T.1).1 ((q : ℤ)-(w+1:ℕ))) :=
  R.simple_log_constituent q hG (simple_face_in_log B E R hi q hG hf)

/-- The exact degree retained by the filtration implies a smooth proper
realization in some nonnegative degree at most the original face degree. -/
theorem simple_face_proper_degree_le (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (stratumHyperConnection B E q)) :
    ∃ n : ℕ, n ≤ q ∧ ∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of K)) (hs : Smooth p),
      IsProper p ∧ G.IsSubquotientOf (@gaussManinConnection Y p hs (n : ℤ)) := by
  rcases simple_face_constituent B E R hi q hG hf with ha | ⟨w,hw,T,hT⟩
  · exact ⟨q,le_rfl,R.sequence.last,R.toBase,R.smooth,R.proper,ha⟩
  · refine ⟨q-(w+1),by omega,(stratumIdeal R.components T.1).subscheme,
      (stratumIdeal R.components T.1).subschemeι ≫ R.toBase,
      (R.smooth_proper_stratum T.1).1,(R.smooth_proper_stratum T.1).2,?_⟩
    have hd : ((q-(w+1) : ℕ) : ℤ) = (q : ℤ)-(w+1:ℕ) := by omega
    rw [hd]
    exact hT

/-- Exclusion in smaller smooth degrees lifts the constituent directly
to the indicated degree on this proper resolution. The geometric
filtration and all its residue maps are constructed, not assumed. -/
theorem simple_face_in_ambient_of_minimal (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (stratumHyperConnection B E q))
    (hmin : ∀ n : ℕ, n < q → ¬ SmoothDegree n G) :
    G.IsSubquotientOf (@gaussManinConnection _ R.toBase R.smooth (q : ℤ)) := by
  rcases simple_face_constituent B E R hi q hG hf with ha | ⟨w,hw,T,hT⟩
  · exact ha
  · have : Smooth ((stratumIdeal R.components T.1).subschemeι ≫ R.toBase) :=
      (R.smooth_proper_stratum T.1).1
    have : IsProper ((stratumIdeal R.components T.1).subschemeι ≫ R.toBase) :=
      (R.smooth_proper_stratum T.1).2
    apply (hmin (q-(w+1)) (by omega)).elim
    refine ⟨(stratumIdeal R.components T.1).subscheme,
      (stratumIdeal R.components T.1).subschemeι ≫ R.toBase,
      inferInstance,inferInstance,inferInstance,?_⟩
    have hd : ((q-(w+1) : ℕ) : ℤ) = (q : ℤ)-(w+1:ℕ) := by omega
    rw [hd]
    exact hT

/-- Degree zero has no lower residue contributions, so every simple
degree-zero constituent of the face lifts to the proper ambient scheme. -/
theorem simple_face_zero_in_ambient (hG : G.Simple)
    (hf : G.IsSubquotientOf (stratumHyperConnection B E 0)) :
    G.IsSubquotientOf (@gaussManinConnection _ R.toBase R.smooth 0) :=
  simple_face_in_ambient_of_minimal B E R hi 0 hG hf (fun _ hn => (Nat.not_lt_zero _ hn).elim)

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory RelativeTopDeRham ParameterCotangent
open PeriodSubquotient RelativePeriodAlgebra FaceStratumDeRham
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (v : Fin c → Option Bool)
  (hB : restrictPolynomial v B ≠ 0)
  {A : Type} [AddCommGroup A] [Module K A] {G : Connection K A}

include hB

/-- For every actual nonempty affine face the compactification is
constructed by resolution. A simple constituent receives a smooth proper
realization in a degree bounded by its original cohomological degree. -/
theorem face_simple_proper_degree_le (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (stratumHyperConnection B (selectedFaces v) q)) :
    ∃ n : ℕ, n ≤ q ∧ ∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of K)) (hs : Smooth p),
      IsProper p ∧ G.IsSubquotientOf (@gaussManinConnection Y p hs (n : ℤ)) :=
  ResolvedOpen.simple_face_proper_degree_le B (selectedFaces v) (faceModel B v hB)
    (face_smoothProperCompactification B v hB).2.2.2.2 q hG hf

end
end BinomialPowerSums.BoundaryResolution
