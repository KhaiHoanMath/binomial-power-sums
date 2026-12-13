import BinomialPowerSums.DivisorialLogLocalTerms
import BinomialPowerSums.LogBoundaryGraded
import BinomialPowerSums.BasisExactSheafification
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Successive quotients of logarithmic forms

Take the quotient by the preceding pole weight on sections and descend
restriction and the exterior differential. Sheafifying gives the associated
graded complex and a short exact sequence with the actual filtration maps.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite GeneratedFormSheaf
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

/-- The weighted terms used before sheafifying the logarithmic complex. -/
abbrev weightTerm (w n : ℕ) (V : (Opens X)ᵒᵖ) :=
  term (onComplement p U) (onComplementD p U) (generators p U w) n V

/-- The image description applies to every weight. -/
theorem weightTerm_eq_image (w n : ℕ) (V : (Opens X)ᵒᵖ) :
    weightTerm p U w n V =
      (ringWeight (toPuncturedRing p U V) n w).map (puncturedUnit p U n V).hom := by
  ext a
  exact member_iff_generator p U w n V a

abbrev weightPresheaf (w n : ℕ) :=
  presheaf (onComplement p U) (onComplementD p U) (generators p U w) n

abbrev weightDifferential (w n : ℕ) :=
  differential (onComplement p U) (onComplementD p U) (generators p U w) n

abbrev weightPresheafComplex (w : ℕ) :=
  generated (onComplement p U) (onComplementD p U) (generators p U w) (onComplementD_squared p U)

variable (w n : ℕ)

/-- The submodule to kill in the next term of the filtration. -/
abbrev lowerTerm (V : (Opens X)ᵒᵖ) :=
  (weightTerm p U w n V).comap (weightTerm p U (w+1) n V).subtype

/-- Sections of the quotient presheaf, prior to sheafification. -/
abbrev gradeTerm (V : (Opens X)ᵒᵖ) :=
  LogBoundary.gradedQuotient (weightTerm p U (w+1) n V) (weightTerm p U w n V)

abbrev projectGrade (V : (Opens X)ᵒᵖ) : weightTerm p U (w+1) n V →ₗ[K] gradeTerm p U w n V :=
  (lowerTerm p U w n V).mkQ

/-- Restriction on the quotient is induced by restriction of forms on the complement. -/
def gradePresheaf : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} K where
  obj V := ModuleCat.of K (gradeTerm p U w n V)
  map {V W} i := ModuleCat.ofHom <|
    (lowerTerm p U w n V).mapQ (lowerTerm p U w n W)
      ((weightPresheaf p U (w+1) n).map i).hom (fun _ hx => Member.restrict i hx)
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x⟩ := x
    exact congrArg (fun f : (weightPresheaf p U (w+1) n).obj V ⟶ _ =>
      projectGrade p U w n V (f x)) ((weightPresheaf p U (w+1) n).map_id V)
  map_comp {V W T} i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x⟩ := x
    exact congrArg (fun f : (weightPresheaf p U (w+1) n).obj V ⟶ _ =>
      projectGrade p U w n T (f x)) ((weightPresheaf p U (w+1) n).map_comp i j)

/-- The exterior differential descends to the quotient. -/
def gradeDifferential : gradePresheaf p U w n ⟶ gradePresheaf p U w (n+1) where
  app V := ModuleCat.ofHom <|
    (lowerTerm p U w n V).mapQ (lowerTerm p U w (n+1) V)
      ((weightDifferential p U (w+1) n).app V).hom (fun _ hx => Member.deriv hx)
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x⟩ := x
    exact congrArg (fun f : (weightPresheaf p U (w+1) n).obj V ⟶ _ =>
      projectGrade p U w (n+1) W (f x)) ((weightDifferential p U (w+1) n).naturality i)

theorem gradeDifferential_squared :
    gradeDifferential p U w n ≫ gradeDifferential p U w (n+1) = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x⟩ := x
  change projectGrade p U w (n+2) V _ = 0
  rw [← (projectGrade p U w (n+2) V).map_zero]
  exact congrArg (fun f : (weightPresheaf p U (w+1) n).obj V ⟶ _ =>
    projectGrade p U w (n+2) V (f x)) (NatTrans.congr_app (differential_squared
      (onComplement p U) (onComplementD p U) (generators p U (w+1)) (onComplementD_squared p U) n) V)

/-- The presheaf complex computing the associated graded after sheafification. -/
def gradeComplex :=
  CochainComplex.of (gradePresheaf p U w) (gradeDifferential p U w) (gradeDifferential_squared p U w)

theorem gradeComplex_d :
    (gradeComplex p U w).d n (n+1) = gradeDifferential p U w n := by
  apply CochainComplex.of_d

/-- The quotient projection is natural on all opens. -/
def projection : weightPresheaf p U (w+1) n ⟶ gradePresheaf p U w n where
  app V := ModuleCat.ofHom (projectGrade p U w n V)
  naturality _ _ _ := rfl

/-- Projection from the next filtered term to the quotient, as a map of complexes. -/
def projectionChain : weightPresheafComplex p U (w+1) ⟶ gradeComplex p U w :=
  CochainComplex.ofHom (projection p U w) fun j => by
    rw [gradeComplex_d, show (weightPresheafComplex p U (w+1)).d j (j+1) =
      weightDifferential p U (w+1) j by apply CochainComplex.of_d]
    rfl

private def step : weightPresheaf p U w n ⟶ weightPresheaf p U (w+1) n where
  app V := ModuleCat.ofHom <| Submodule.inclusion (show weightTerm p U w n V ≤
    weightTerm p U (w+1) n V from fun _ hx => generated_mono p U (Nat.le_succ w) hx)
  naturality _ _ _ := rfl

private def stepSequence : ShortComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} K) :=
  ShortComplex.mk (step p U w n) (projection p U w n) (by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero (lowerTerm p U w n V)).mpr x.2)

private theorem stepSequence_shortExact (V : Opens X) :
    ((stepSequence p U w n).map ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} K)).obj (op V))).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' := (Submodule.Quotient.mk_eq_zero (lowerTerm p U w n (op V))).mp hx
    exact ⟨⟨x.1, hx'⟩, Subtype.ext rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective
      (show weightTerm p U w n (op V) ≤ weightTerm p U (w+1) n (op V)
        from fun _ hx => generated_mono p U (Nat.le_succ w) hx))
  · exact (ModuleCat.epi_iff_surjective _).mpr (lowerTerm p U w n (op V)).mkQ_surjective

private abbrev sh := (sheafify (K := K) (X := TopCat.of X)).mapHomologicalComplex (ComplexShape.up ℕ)

/-- The associated graded complex of sheaves in positive weight. -/
def gradedSheafComplex := sh.obj (gradeComplex p U w)

/-- The filtration step, with the actual transition of the global logarithmic filtration. -/
def gradeSequence : ShortComplex (CochainComplex (TopCat.Sheaf (ModuleCat.{u} K) X) ℕ) :=
  ShortComplex.mk (transition p U (Nat.le_succ w)) (sh.map (projectionChain p U w)) (by
    apply HomologicalComplex.hom_ext
    intro i
    exact ((stepSequence p U w i).map (sheafify (K := K) (X := TopCat.of X))).zero)

/-- Short exactness of the successive weight sequences as complexes of sheaves. -/
theorem gradeSequence_shortExact : (gradeSequence p U w).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  have h : Opens.IsBasis (Set.range (fun V : Opens X => V)) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    exact ⟨V, ⟨V, rfl⟩, hx, le_rfl⟩
  exact BasisSheafification.shortExact_of_basis _ h (stepSequence p U w i)
    (stepSequence_shortExact p U w i)

end
end BinomialPowerSums.DivisorialLog
