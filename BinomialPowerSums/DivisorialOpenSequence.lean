import BinomialPowerSums.KatzOdaOpenRestriction
import BinomialPowerSums.DivisorialRingNaturality

/-! # Restricting the logarithmic Katz–Oda sequence to the open

Both vertical maps from ordinary to logarithmic forms become isomorphisms
on the given open. There we use their inverses, then take adjoints on the
ambient scheme. This yields a morphism to the direct image of the ordinary
Katz–Oda sequence with the expected map on the relative terms.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior
open ParameterCotangent DerivedOpenDirectImage
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

section Delay
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {A : CochainComplex D ℕ} {B : CochainComplex C ℕ}

/-- Right-shifting a map into the termwise image under an additive functor. -/
def delayIntoImage (v : A ⟶ (F.mapHomologicalComplex (.up ℕ)).obj B) :
    degreeDelay A ⟶ (F.mapHomologicalComplex (.up ℕ)).obj (degreeDelay B) :=
  let m : ∀ n : ℕ, (degreeDelay A).X n ⟶ F.obj ((degreeDelay B).X n)
    | 0 => 0
    | n+1 => v.f n
  CochainComplex.ofHom m (by
    intro n
    cases n with
    | zero => exact (Limits.isZero_zero _).eq_of_src _ _
    | succ n =>
      erw [degreeDelay_succ_d A n, Functor.mapHomologicalComplex_obj_d, degreeDelay_succ_d B n]
      rw [Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp]
      exact congrArg Neg.neg (v.comm n (n+1)))

end Delay


variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) (b : Option ℕ)
private abbrev V := SchemeForms.regularAlgebras p
private abbrev W := SchemeForms.regularAlgebras (j ≫ p)
private abbrev U := j.opensRange
private abbrev P := pullComplex j ℚ
private abbrev pull := j.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℚ)
private abbrev F := direct ℚ j.base
private abbrev D := directComplex j ℚ
private abbrev rIso {T : TopCat.{0}} (M : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) :=
  relativeOverBaseIso (k:=ℚ) M
private abbrev i := (P j).map (relativeRegular (V p) (U j) b)
private abbrev k := (P j).map (regularHom (lower (V p)) (U j) b)

private instance : IsIso (k j p b) := regularHom_open_isIso _ j b

private instance : IsIso (i j p b) := by
  let g := regularHom (V p) (U j) b
  have hi : IsIso ((pullComplex j K).map g) := regularHom_open_isIso _ j b
  have h : i j p b ≫ (P j).map (relativeIso (V p) (U j) b).hom =
      (P j).map (rIso (V p)).hom ≫ (restrictQ Y).map ((pullComplex j K).map g) := by
    unfold i
    rw [← Functor.map_comp, relativeRegular_iso, Functor.map_comp]
    rfl
  apply (isIso_comp_right_iff (i j p b) ((P j).map (relativeIso (V p) (U j) b).hom)).mp
  rw [h]
  infer_instance

private def relOnOpen := inv (i j p b) ≫ openRelative j p
private def absOnOpen := inv (k j p b) ≫ openAbsolute j p


private theorem relOnOpen_scalar :
    relOnOpen j p b ≫ (rIso (W j p)).hom =
      (P j).map (relativeIso (V p) (U j) b).hom ≫
        (restrictQ Y).map (regularOpenIso j b p).inv := by
  apply (cancel_epi (i j p b)).mp
  have hi₀ : i j p b ≫ relOnOpen j p b = openRelative j p := IsIso.hom_inv_id_assoc _ _
  rw [← Category.assoc, hi₀, openRelative_scalar]
  let g := regularHom (V p) (U j) b
  have h : i j p b ≫ (P j).map (relativeIso (V p) (U j) b).hom =
      (P j).map (rIso (V p)).hom ≫ (restrictQ Y).map ((pullComplex j K).map g) := by
    unfold i
    rw [← Functor.map_comp, relativeRegular_iso, Functor.map_comp]
    rfl
  have hi : IsIso ((pullComplex j K).map g) := regularHom_open_isIso _ j b
  have he : (pullComplex j K).map g ≫ (regularOpenIso j b p).inv = (deRhamOpenIso p j).hom := by
    change (asIso ((pullComplex j K).map g)).hom ≫
      (asIso ((pullComplex j K).map g)).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, he]

private theorem i_dz (n : ℕ) :
    (i j p b).f n ≫ (pull j).map ((sequence (V p) (U j) b).f.f (n+1)) =
      (pull j).map ((katzOdaSequence (V p)).f.f (n+1)) ≫ (k j p b).f (n+1) :=
  by
    have h := congrArg (fun f => HomologicalComplex.Hom.f ((P j).map f) (n+1))
      (sequenceRegular (V p) (U j) b).comm₁₂
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h

private theorem k_proj (n : ℕ) :
    (k j p b).f n ≫ (pull j).map ((sequence (V p) (U j) b).g.f n) =
      (pull j).map ((katzOdaSequence (V p)).g.f n) ≫ (i j p b).f n := by
  have h := congrArg (fun f => HomologicalComplex.Hom.f ((P j).map f) n)
    (sequenceRegular (V p) (U j) b).comm₂₃
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private theorem relOnOpen_dz (n : ℕ) :
    (relOnOpen j p b).f n ≫ (katzOdaSequence (W j p)).f.f (n+1) =
      (pull j).map ((sequence (V p) (U j) b).f.f (n+1)) ≫ (absOnOpen j p b).f (n+1) := by
  apply (cancel_epi ((i j p b).f n)).mp
  have h : i j p b ≫ relOnOpen j p b = openRelative j p := IsIso.hom_inv_id_assoc _ _
  have h' : k j p b ≫ absOnOpen j p b = openAbsolute j p := IsIso.hom_inv_id_assoc _ _
  rw [← Category.assoc, ← HomologicalComplex.comp_f, h,
    ← Category.assoc, i_dz, Category.assoc, ← HomologicalComplex.comp_f, h']
  exact openRelative_dz j p n


private theorem absOnOpen_proj (n : ℕ) :
    (absOnOpen j p b).f n ≫ (katzOdaSequence (W j p)).g.f n =
      (pull j).map ((sequence (V p) (U j) b).g.f n) ≫ (relOnOpen j p b).f n := by
  apply (cancel_epi ((k j p b).f n)).mp
  have h : i j p b ≫ relOnOpen j p b = openRelative j p := IsIso.hom_inv_id_assoc _ _
  have h' : k j p b ≫ absOnOpen j p b = openAbsolute j p := IsIso.hom_inv_id_assoc _ _
  rw [← Category.assoc, ← HomologicalComplex.comp_f, h',
    ← Category.assoc, k_proj, Category.assoc, ← HomologicalComplex.comp_f (i j p b) (relOnOpen j p b), h]
  exact openAbsolute_proj j p n

private def relAdj := unit j ℚ _ ≫ (D j).map (relOnOpen j p b)
private def absAdj := unit j ℚ _ ≫ (D j).map (absOnOpen j p b)

private theorem adj_square {A B : TopCat.Sheaf (ModuleCat.{0} ℚ) X}
    {C E : TopCat.Sheaf (ModuleCat.{0} ℚ) Y}
    (a : (pull j).obj A ⟶ C) (d : (pull j).obj B ⟶ E)
    (u : A ⟶ B) (v : C ⟶ E) (h : a ≫ v = (pull j).map u ≫ d) :
    (unitSheaf j ℚ A ≫ (F j).map a) ≫ (F j).map v =
      u ≫ (unitSheaf j ℚ B ≫ (F j).map d) := by
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc,
    unitSheaf_naturality, Category.assoc]


/-- Restriction of absolute and relative logarithmic forms to the ordinary
direct image of the Katz–Oda sequence of the open. -/
def openSequenceMap : sequence (V p) (U j) b ⟶
    (katzOdaSequence (W j p)).map (D j) := by
  refine ShortComplex.homMk (delayIntoImage (F j) (relAdj j p b))
    (absAdj j p b) (relAdj j p b) ?_ ?_
  · apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact (Limits.isZero_zero _).eq_of_src _ _
    | succ n =>
      exact adj_square j ((relOnOpen j p b).f n) ((absOnOpen j p b).f (n+1))
        ((sequence (V p) (U j) b).f.f (n+1)) ((katzOdaSequence (W j p)).f.f (n+1))
        (relOnOpen_dz j p b n)
  · apply HomologicalComplex.hom_ext
    intro n
    exact adj_square j ((absOnOpen j p b).f n) ((relOnOpen j p b).f n)
      ((sequence (V p) (U j) b).g.f n) ((katzOdaSequence (W j p)).g.f n)
      (absOnOpen_proj j p b n)

theorem openSequenceMap_delay (n : ℕ) :
    (openSequenceMap j p b).τ₁.f (n+1) = (openSequenceMap j p b).τ₃.f n := rfl

/-- The quotient map is scalar restriction of the usual adjoint. -/
theorem openSequenceMap_quotient :
    (openSequenceMap j p b).τ₃ =
      (relativeIso (V p) (U j) b).hom ≫
        (restrictQ X).map (adjoint j K p b) ≫ (D j).map (rIso (W j p)).inv := by
  apply (cancel_mono ((D j).map (rIso (W j p)).hom)).mp
  change (unit j ℚ _ ≫ (D j).map (relOnOpen j p b)) ≫ _ = _
  rw [Category.assoc, ← Functor.map_comp, relOnOpen_scalar, Functor.map_comp,
    ← Category.assoc, unit_naturality, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, (D j).map_id]
  erw [Category.comp_id]
  unfold adjoint
  rw [Functor.map_comp]
  rfl

end
end BinomialPowerSums.DivisorialLog.RingComplex
