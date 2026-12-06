import BinomialPowerSums.KatzOdaSheafExact

/-! # The canonical short exact sequence of de Rham complexes

In degree zero the projection is an isomorphism. In positive degrees
the kernel is insertion of dz and the differential on that kernel is
minus the relative de Rham differential. This gives the short exact
sequence of complexes used to define the Gauss–Manin connection. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ

section Shift
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] (F : CochainComplex C ℕ)

private def delayX : ℕ → C
  | 0 => 0
  | n+1 => F.X n

private def delayD : (n : ℕ) → delayX F n ⟶ delayX F (n+1)
  | 0 => 0
  | n+1 => -F.d n (n+1)

/-- The cochain complex shifted right by one in nonnegative degrees. -/
def degreeDelay : CochainComplex C ℕ :=
  CochainComplex.of (delayX F) (delayD F) (fun n => by
    cases n with
    | zero => exact zero_comp
    | succ i => simp only [delayD, neg_comp, comp_neg, neg_neg, HomologicalComplex.d_comp_d])

private theorem degreeDelay_zero_d : (degreeDelay F).d 0 1 = 0 :=
  CochainComplex.of_d _ (delayD F) 0

private theorem degreeDelay_succ_d (q : ℕ) :
    (degreeDelay F).d (q+1) (q+2) = -F.d q (q+1) :=
  CochainComplex.of_d _ (delayD F) (q+1)
end Shift

variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K))
private abbrev V := SchemeForms.regularAlgebras p
private abbrev F := relativeOverBase (k := ℚ) (V p)
private abbrev A := fromAlgebraPresheaf (V p ⋙ lowerAlgebras ℚ K)

private def shiftedDz : (q : ℕ) → (degreeDelay (F p)).X q ⟶ (A p).X q
  | 0 => 0
  | q+1 => insertDzSheaf (V p) q

private def shiftedInsertion : degreeDelay (F p) ⟶ A p :=
  CochainComplex.ofHom (shiftedDz p) (fun q => by
    cases q with
    | zero => simp only [shiftedDz, degreeDelay_zero_d, zero_comp]
    | succ q =>
      change insertDzSheaf (V p) q ≫ (A p).d (q+1) (q+2) =
        (degreeDelay (F p)).d (q+1) (q+2) ≫ insertDzSheaf (V p) (q+1)
      rw [degreeDelay_succ_d, neg_comp, insertDzSheaf_d])

/-- The canonical Katz–Oda sequence of sheaf complexes over ℚ. -/
def katzOdaSequence :=
  ShortComplex.mk (shiftedInsertion p) (baseProjectionSheafComplex (k := ℚ) (V p)) (by
    apply HomologicalComplex.hom_ext
    intro q
    cases q with
    | zero => exact zero_comp
    | succ q => exact insertDzSheaf_proj (V p) q)

/-- Short exactness for every smooth scheme over ℚ(z), in all degrees. -/
theorem katzOdaSequence_shortExact [Smooth p] : (katzOdaSequence p).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  cases q with
  | zero =>
    let T := (katzOdaSequence p).map (HomologicalComplex.eval _ _ 0)
    have hu : IsIso T.g := baseProjectionSheafComplex_iso_zero (k := ℚ) (V p)
    refine ShortComplex.ShortExact.mk' ((T.exact_iff_mono (by rfl)).2 (inferInstance : Mono T.g)) ?_ ?_
    · change Mono (0 : (0 : (TopCat.of X).Sheaf (ModuleCat ℚ)) ⟶ (A p).X 0)
      infer_instance
    · exact (inferInstance : Epi T.g)
  | succ q => exact parameterFormSequence_shortExact p q

end
end BinomialPowerSums.UniversalExterior
