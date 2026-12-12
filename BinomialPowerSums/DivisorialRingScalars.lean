import BinomialPowerSums.DivisorialRingSequence
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Rational functions acting on relative logarithmic forms

Multiplication by a coefficient is a morphism of relative complexes.
We restrict scalars on this morphism before sheafification, as in the
quotient term of the logarithmic Katz–Oda sequence.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{0}} (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) (U : Opens X)
    (b : Option ℕ)

private abbrev P (n : ℕ) : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} K := presheaf R U b n

/-- Multiplication by a rational function, viewed over ℚ on each presheaf. -/
abbrev scalarRelativeP (a : K) (n : ℕ) : relP R U b n ⟶ relP R U b n :=
  Functor.whiskerRight (a • 𝟙 (P R U b n)) res

private theorem scalarRelativeP_d (a : K) (n : ℕ) :
    scalarRelativeP R U b a n ≫ relD R U b n =
      relD R U b n ≫ scalarRelativeP R U b a (n+1) := by
  apply NatTrans.ext
  funext V
  let g := (differential R U b n).app V
  change res.map (a • 𝟙 ((P R U b n).obj V)) ≫ res.map g =
    res.map g ≫ res.map (a • 𝟙 ((P R U b (n+1)).obj V))
  rw [← Functor.map_comp, ← Functor.map_comp, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

/-- Scalar multiplication on the relative term of the logarithmic
Katz–Oda sequence, for finite weight or for all logarithmic forms. -/
def scalarRelative (a : K) : relative R U b ⟶ relative R U b :=
  CochainComplex.ofHom (fun n => shQ.map (scalarRelativeP R U b a n)) fun n => by
    rw [relative_d, ← Functor.map_comp, ← Functor.map_comp, scalarRelativeP_d]

theorem scalarRelative_f (a : K) (n : ℕ) :
    (scalarRelative R U b a).f n = shQ.map (scalarRelativeP R U b a n) := rfl

end
end BinomialPowerSums.DivisorialLog.RingComplex
