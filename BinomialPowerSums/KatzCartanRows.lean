import BinomialPowerSums.KatzOrderOperators
import BinomialPowerSums.KatzIntegralRelative
import BinomialPowerSums.KatzIntegralAction

/-! # Absolute and kernel lifts of ordered integral Čech cochains

On every nonempty intersection use its chosen spatial splitting to lift
a relative form. The other lift takes values in the kernel complex, with
the sign for the shift and the factor 1/z converting the Euler action
back to the parameter derivative.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ProjectivePolynomialChart
open KatzCech (Cell Cx Row Sec entry entry_self degree_eq deg meet)
open KatzAbsolute KatzOrder Katz KaehlerLie ParameterCotangent RelativePeriodAlgebra
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter ProjectiveAtlas.lower
attribute [local instance 2500] AffineKatzOda.rationalTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 30000
local notation "K" => RatFunc ℚ

section Index

variable {X : TopCat.{0}} {σ : Type} (U : σ → Opens X) (A : Cx X) (m : ℤ)

private def readNat (W : Opens X) (v : ∀ n : ℕ, Sec A n W) :
    (k : ℤ) → Sec A k W
  | .ofNat n => v n
  | .negSucc _ => 0

private def assemble (v : ∀ t : Cell σ, ∀ n : ℕ, Sec A n (⊤ ⊓ meet U t)) :
    Row U A m ⊤ :=
  fun t => readNat A _ (v t) (m-deg t)

private theorem read_assemble (v : ∀ t : Cell σ, ∀ n : ℕ, Sec A n (⊤ ⊓ meet U t))
    (t : Cell σ) (k : ℤ) (h : m+1 - t.val.card = k) :
    entry U A m ⊤ t.val k (⊤ ⊓ meet U t) (assemble U A m v) =
      readNat A _ (v t) k := by
  have he := (degree_eq m t).trans h
  clear h
  subst k
  exact entry_self U A m ⊤ t _

end Index

variable {σ : Type} [Fintype σ] [LinearOrder σ] {Y : Scheme.{0}}
  (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K) [IsClosedImmersion e]
  (he : e ≫ structureMap σ K = p) (s : Finset K) (m : ℤ)


variable (L : ∀ t : Finset σ, t.Nonempty → Lift K ((topAtlas p e he).A t))

private def absPart (x : Term ((topAtlas p e he).presheaf s) m) (t : Cell σ) (n : ℕ) :
    Sec (sequence p).X₂ n (⊤ ⊓ meet (cover e) t) :=
  (absIso p (affine_topRegion e t.prop) n).hom
    (spatialSection (A := (topAtlas p e he).A _) (L t.val t.prop).P
      (L t.val t.prop).onBase n ((x t.val).val n).val)

/-- A spatial absolute lift on each affine intersection. -/
def absRow (x : Term ((topAtlas p e he).presheaf s) m) : Row (cover e) (sequence p).X₂ m ⊤ :=
  assemble (cover e) (sequence p).X₂ m (absPart p e he s m L x)

theorem entry_absRow (x : Term ((topAtlas p e he).presheaf s) m) {t : Finset σ} (ht : t.Nonempty) {n : ℕ}
    (hn : (n:ℤ) + t.card = m+1) :
    entry (cover e) (sequence p).X₂ m ⊤ t (n:ℤ) (⊤ ⊓ region e t) (absRow p e he s m L x) =
      (absIso p (affine_topRegion e ht) n).hom
        (spatialSection (A := (topAtlas p e he).A _) (L t ht).P (L t ht).onBase n ((x t).val n).val) :=
  read_assemble (cover e) (sequence p).X₂ m (absPart p e he s m L x)
    ⟨t,ht⟩ n (by dsimp; omega)

private def kerPart (x : Term ((topAtlas p e he).presheaf s) m) (t : Cell σ) :
    (n : ℕ) → Sec (sequence p).X₁ n (⊤ ⊓ meet (cover e) t)
  | 0 => 0
  | n+1 => (kerIso p (affine_topRegion e t.prop) n).hom
      (show AffineComparison.Rel ((topAtlas p e he).A t.val) n from
        ((-1 : ℤ)^depth t.val) • ((RatFunc.X : K)⁻¹ • ((x t.val).val n).val))

/-- The cochain in the delayed complex representing the signed derivative. -/
def kerRow (x : Term ((topAtlas p e he).presheaf s) m) : Row (cover e) (sequence p).X₁ (m+1) ⊤ :=
  assemble (cover e) (sequence p).X₁ (m+1) (kerPart p e he s m x)

theorem entry_kerRow (x : Term ((topAtlas p e he).presheaf s) m) {t : Finset σ} (ht : t.Nonempty) {n : ℕ}
    (hn : (n:ℤ) + t.card = m+1) :
    entry (cover e) (sequence p).X₁ (m+1) ⊤ t ((n:ℤ)+1) (⊤ ⊓ region e t)
      (kerRow p e he s m x) =
      (kerIso p (affine_topRegion e ht) n).hom
        (show AffineComparison.Rel ((topAtlas p e he).A t) n from
        ((-1 : ℤ)^depth t) • ((RatFunc.X : K)⁻¹ • ((x t).val n).val)) :=
  read_assemble (cover e) (sequence p).X₁ (m+1) (kerPart p e he s m x)
    ⟨t,ht⟩ ((n:ℤ)+1) (by dsimp; omega)

theorem entry_kerRow_zero (x : Term ((topAtlas p e he).presheaf s) m) {t : Finset σ} (ht : t.Nonempty)
    (hn : (t.card:ℤ) = m+1+1) :
    entry (cover e) (sequence p).X₁ (m+1) ⊤ t 0 (⊤ ⊓ region e t) (kerRow p e he s m x) = 0 :=
  read_assemble (cover e) (sequence p).X₁ (m+1) (kerPart p e he s m x)
    ⟨t,ht⟩ 0 (by dsimp; omega)

end
end BinomialPowerSums.KatzProjective
