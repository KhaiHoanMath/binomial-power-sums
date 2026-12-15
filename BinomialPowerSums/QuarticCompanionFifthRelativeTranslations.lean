import BinomialPowerSums.QuarticCompanionFifthRelativeStabilizer

/-!
# Every conifold transvection parameter fixes the quartic factor

All complex logarithm translations restrict to the actual joint solution
ring.  Their fraction-field actions fix the complete quartic factor and
intertwine exactly with the published fifth conifold translations.
-/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] quarticRingDifferential
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionRingComparison.conifoldDifferential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩
local instance : Algebra FifthRing (FractionRing FifthRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing FifthRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := FifthRing)

private theorem exists_ringTranslation (t : ℂ) :
    ∃ e : Ring ≃ₐ[K] Ring,
      (∀ x, (e x : ConifoldField.Field) =
        FifthConifoldTranslations.ambientTranslation t x) ∧
      ∀ x, e x′ = (e x)′ := by
  exact differential_map_solutionRing_automorphism FifthConifoldComplex.constants
    QuarticCompanionFifthJoint.systemMatrix QuarticCompanionFifthJoint.Conifold.fundamentalUnit
    QuarticCompanionFifthJoint.Conifold.equation
    ((FifthConifoldTranslations.ambientTranslation t).toAlgHom.comp Ring.val)
    (fun x => (FifthConifoldTranslations.ambientTranslation_differential t x).symm)

def ringTranslation (t : ℂ) : Ring ≃ₐ[K] Ring := Classical.choose (exists_ringTranslation t)

theorem ringTranslation_coe (t : ℂ) (x : Ring) :
    (ringTranslation t x : ConifoldField.Field) =
      FifthConifoldTranslations.ambientTranslation t x :=
  (Classical.choose_spec (exists_ringTranslation t)).1 x

theorem ringTranslation_differential (t : ℂ) (x : Ring) :
    ringTranslation t x′ = (ringTranslation t x)′ :=
  (Classical.choose_spec (exists_ringTranslation t)).2 x

def translation (t : ℂ) : Extension ≃ₐ[K] Extension :=
  DifferentialFraction.equivalence (ringTranslation t)

theorem translation_differential (t : ℂ) : IsDifferential (translation t) :=
  DifferentialFraction.equivalence_differential _ (ringTranslation_differential t)

theorem ambientTranslation_quarticUnit (t : ℂ) :
    mapUnit (FifthConifoldTranslations.ambientTranslation t).toRingHom
      QuarticCompanionAffine.Conifold.fundamentalUnit =
        QuarticCompanionAffine.Conifold.fundamentalUnit := by
  apply Units.ext
  ext i j
  exact QuarticCompanionAffine.Conifold.translation_fixed t i j

theorem ambientTranslation_quarticRing (t : ℂ) (x : QuarticRing) :
    FifthConifoldTranslations.ambientTranslation t x = (x : ConifoldField.Field) := by
  have hall (a : ConifoldField.Field) (ha : a ∈ QuarticRing) :
      FifthConifoldTranslations.ambientTranslation t a = a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      calc
        FifthConifoldTranslations.ambientTranslation t
            (coordinates QuarticCompanionAffine.Conifold.fundamentalUnit i) =
            coordinates (mapUnit (FifthConifoldTranslations.ambientTranslation t).toRingHom
              QuarticCompanionAffine.Conifold.fundamentalUnit) i :=
          (coordinates_mapUnit (FifthConifoldTranslations.ambientTranslation t).toRingHom
            QuarticCompanionAffine.Conifold.fundamentalUnit i).symm
        _ = _ := by rw [ambientTranslation_quarticUnit]
    | algebraMap a => exact (FifthConifoldTranslations.ambientTranslation t).commutes a
    | add a b _ _ ha hb => rw [map_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,ha,hb]
  exact hall x x.property

theorem ringTranslation_quarticRingMap (t : ℂ) (x : QuarticRing) :
    ringTranslation t (quarticRingMap x) = quarticRingMap x := by
  apply Subtype.ext
  rw [ringTranslation_coe]
  exact ambientTranslation_quarticRing t x

theorem translation_quarticToFraction (t : ℂ) (x : QuarticRing) :
    translation t (quarticToFraction x) = quarticToFraction x := by
  change DifferentialFraction.equivalence (ringTranslation t)
    (algebraMap Ring Extension (quarticRingMap x)) =
      algebraMap Ring Extension (quarticRingMap x)
  rw [DifferentialFraction.equivalence_algebraMap,ringTranslation_quarticRingMap]

theorem translation_fixesQuartic (t : ℂ) : FixesQuartic (translation t) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [quarticUnit,coordinates_mapUnit]
    exact translation_quarticToFraction t _
  | algebraMap a => exact (translation t).commutes a
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]

theorem ringTranslation_fifthRingMap (t : ℂ) (x : FifthRing) :
    ringTranslation t (fifthRingMap x) =
      fifthRingMap (FifthConifoldTranslations.ringTranslation t x) := by
  apply Subtype.ext
  rw [ringTranslation_coe]
  rfl

theorem translation_fifthToFraction (t : ℂ) (x : FifthRing) :
    translation t (fifthToFraction x) =
      fifthToFraction (FifthConifoldTranslations.ringTranslation t x) := by
  change DifferentialFraction.equivalence (ringTranslation t)
    (algebraMap Ring Extension (fifthRingMap x)) =
      algebraMap Ring Extension (fifthRingMap (FifthConifoldTranslations.ringTranslation t x))
  rw [DifferentialFraction.equivalence_algebraMap,ringTranslation_fifthRingMap]

theorem translation_fifthFractionMap (t : ℂ) (x : FractionRing FifthRing) :
    translation t (fifthFractionMap x) =
      fifthFractionMap (FifthConifoldTranslations.fractionTranslation t x) := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective FifthRing x
  simp only [map_div₀,FifthConifoldTranslations.fractionTranslation,
    DifferentialFraction.equivalence_algebraMap,fifthFractionMap,
    DifferentialFraction.embedding_algebraMap,translation_fifthToFraction]

/-- The supported joint action induces exactly the actual fifth conifold flow. -/
theorem translation_intertwines (t : ℂ) :
    Intertwines (translation t) (FifthConifoldTranslations.conifoldTranslation t) := by
  intro x
  have he : FifthConifoldTransport.comparison.symm
      ((FifthConifoldTranslations.conifoldTranslation t).val x) =
        FifthConifoldTranslations.fractionTranslation t (FifthConifoldTransport.comparison.symm x) := by
    change FifthConifoldTransport.comparison.symm
      (FifthConifoldTransport.comparison
        (FifthConifoldTranslations.fractionTranslation t (FifthConifoldTransport.comparison.symm x))) = _
    rw [FifthConifoldTransport.comparison.symm_apply_apply]
  change translation t (fifthFractionMap (FifthConifoldTransport.comparison.symm x)) =
    fifthFractionMap (FifthConifoldTransport.comparison.symm
      ((FifthConifoldTranslations.conifoldTranslation t).val x))
  rw [he,translation_fifthFractionMap]

/-- Every complex conifold translation occurs in the actual relative image. -/
theorem conifoldTranslation_mem_supported (t : ℂ) :
    FifthConifoldTranslations.conifoldTranslation t ∈ supported :=
  ⟨translation t,translation_differential t,translation_fixesQuartic t,
    translation_intertwines t⟩

end
end BinomialPowerSums.QuarticCompanionFifthRelative
