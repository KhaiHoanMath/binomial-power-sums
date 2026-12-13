import BinomialPowerSums.DivisorialRingSequence
import BinomialPowerSums.DivisorialRingOpen
import BinomialPowerSums.DerivedBoundaryExtension

/-! # Naturality of the logarithmic Katz–Oda sequence

The inclusions from regular forms and the inclusions between pole weights
act simultaneously on the three complexes. On the delayed term they are
the signed shift of the relative map. Comparison with scalar restriction
on vector sheaves intertwines these maps with the original K-linear ones.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ParameterCotangent DerivedBoundary
open scoped ZeroObject
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

variable {X : TopCat.{0}} (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) (U : Opens X)
    (b : Option ℕ)

private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
abbrev restrictQ (X : TopCat.{0}) := (restrictVectorSheaves ℚ K X).mapHomologicalComplex (.up ℕ)

private instance res_preserves : (J X).PreservesSheafification res := by
  constructor
  intro P Q f h
  change (J X).W (Functor.whiskerRight f res)
  rw [(J X).W_iff_isLocallyBijective] at h ⊢
  refine ⟨⟨fun x y hxy => h.1.equalizerSieve_mem x y hxy⟩,
    ⟨fun y => h.2.imageSieve_mem y⟩⟩

private abbrev e (X : TopCat.{0}) := sheafComposeNatIso (J X) res
  (sheafificationAdjunction (J X) (ModuleCat K)) (sheafificationAdjunction (J X) (ModuleCat ℚ))

/-- Scalar restriction on each presheaf or on its associated sheaf gives
canonically isomorphic logarithmic complexes. -/
def relativeIso : relative R U b ≅ (restrictQ X).obj (sheafComplex R U b) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (e X).app (presheaf R U b n)) ?_
  rintro n j rfl
  rw [relative_d, Functor.mapHomologicalComplex_obj_d, sheafComplex_d]
  exact ((e X).hom.naturality (differential R U b n)).symm

/-- Relative inclusion of a regular form, over ℚ. -/
def relativeRegular : relativeOverBase (k:=ℚ) R ⟶ relative R U b :=
  CochainComplex.ofHom (fun n => shQ.map (Functor.whiskerRight (regular R U b n) res)) fun n => by
    rw [relative_d, show (relativeOverBase (k:=ℚ) R).d n (n+1) =
      shQ.map (Functor.whiskerRight (presheafDifferential R n) res) by apply CochainComplex.of_d]
    rw [← Functor.map_comp, ← Functor.map_comp]
    unfold relD
    rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, regular_d]

theorem relativeRegular_iso :
    relativeRegular R U b ≫ (relativeIso R U b).hom =
      (relativeOverBaseIso (k:=ℚ) R).hom ≫ (restrictQ X).map (regularHom R U b) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (e X).hom.naturality (regular R U b n)

/-- The ordinary Katz–Oda sequence maps to each filtered sequence. -/
def sequenceRegular : katzOdaSequence R ⟶ sequence R U b := by
  refine ShortComplex.homMk (delayMap (relativeRegular R U b))
    (regularHom (lower R) U b) (relativeRegular R U b) ?_ ?_
  · apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact (isZero_zero _).eq_of_src _ _
    | succ n =>
      change shQ.map (Functor.whiskerRight (regular R U b n) res) ≫ shQ.map (dzP R U b n) =
        shQ.map (Functor.whiskerLeft R (wedgeDzNat n)) ≫ shQ.map (regular (lower R) U b (n+1))
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg shQ.map
      apply NatTrans.ext
      funext V
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact CategoryTheory.congr_fun ((wedgeDzNat n).naturality (R.map (restrictionArrow U V))) x
  · apply HomologicalComplex.hom_ext
    intro n
    change shQ.map (regular (lower R) U b n) ≫ shQ.map (projP R U b n) =
      shQ.map (Functor.whiskerLeft R (baseProjectionNat (k:=ℚ) n)) ≫
        shQ.map (Functor.whiskerRight (regular R U b n) res)
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg shQ.map
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact CategoryTheory.congr_fun
      ((baseProjectionNat (k:=ℚ) n).naturality (R.map (restrictionArrow U V))) x

variable {b} {c : Option ℕ} (h : Below b c)

/-- Increasing the relative weight over the base field ℚ. -/
def relativeIncrease : relative R U b ⟶ relative R U c :=
  CochainComplex.ofHom (fun n => shQ.map (Functor.whiskerRight (step R U h n) res)) fun n => by
    rw [relative_d, relative_d, ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg shQ.map
    apply NatTrans.ext
    funext V
    rfl

theorem relativeIncrease_iso :
    relativeIncrease R U h ≫ (relativeIso R U c).hom =
      (relativeIso R U b).hom ≫ (restrictQ X).map (sheafIncrease R U h) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (e X).hom.naturality (step R U h n)

/-- The Katz–Oda sequence is natural for increases of the pole bound. -/
def sequenceIncrease : sequence R U b ⟶ sequence R U c := by
  refine ShortComplex.homMk (delayMap (relativeIncrease R U h))
    (sheafIncrease (lower R) U h) (relativeIncrease R U h) ?_ ?_
  · apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact (isZero_zero _).eq_of_src _ _
    | succ n =>
      change shQ.map (Functor.whiskerRight (step R U h n) res) ≫ shQ.map (dzP R U c n) =
          shQ.map (dzP R U b n) ≫ shQ.map (step (lower R) U h (n+1))
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl
  · apply HomologicalComplex.hom_ext
    intro n
    change shQ.map (step (lower R) U h n) ≫ shQ.map (projP R U c n) =
        shQ.map (projP R U b n) ≫ shQ.map (Functor.whiskerRight (step R U h n) res)
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

theorem relativeRegular_increase :
    relativeRegular R U b ≫ relativeIncrease R U h = relativeRegular R U c := by
  apply HomologicalComplex.hom_ext
  intro n
  change shQ.map (Functor.whiskerRight (regular R U b n) res) ≫
      shQ.map (Functor.whiskerRight (step R U h n) res) =
    shQ.map (Functor.whiskerRight (regular R U c n) res)
  rw [← Functor.map_comp]
  rfl

theorem sequenceRegular_increase :
    sequenceRegular R U b ≫ sequenceIncrease R U h = sequenceRegular R U c := by
  apply ShortComplex.hom_ext
  · apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact (isZero_zero _).eq_of_src _ _
    | succ n => exact congrArg (fun f => HomologicalComplex.Hom.f f n) (relativeRegular_increase R U h)
  · exact regularHom_increase (lower R) U h
  · exact relativeRegular_increase R U h

end
end BinomialPowerSums.DivisorialLog.RingComplex
