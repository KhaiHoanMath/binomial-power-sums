import BinomialPowerSums.IteratedDegreeDelayTerms
import BinomialPowerSums.DerivedBoundaryExtension

/-! # Functoriality of the iterated signed delay

The induced map on nonnegative complexes commutes with reading a term
after the w initial zeros and with shifting back after extension to the
integers. -/

namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory Limits DerivedBoundary HomologicalComplex
open scoped ZeroObject
variable {C : Type*} [Category* C] [Abelian C] {G B : CochainComplex C ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Apply the same signed delay to both sides of a cochain map. -/
def iteratedDelayMap (g : G ⟶ B) (w : ℕ) : iteratedDelay G w ⟶ iteratedDelay B w := by
  induction w generalizing G B with
  | zero => exact g
  | succ w ih => exact ih (delayMap g)

private theorem transport_f (g : G ⟶ B) {i j : ℕ} (h : i = j) :
    g.f i ≫ (B.XIsoOfEq h).hom = (G.XIsoOfEq h).hom ≫ g.f j := by
  subst j
  simp

/-- The component in degree w+q is the original map in degree q. -/
@[reassoc]
theorem iteratedDelayMap_f (g : G ⟶ B) (w q : ℕ) :
    (iteratedDelayMap g w).f (w+q) ≫ (iteratedDelayXIso B w q).hom =
      (iteratedDelayXIso G w q).hom ≫ g.f q := by
  induction w generalizing G B q with
  | zero => exact transport_f g (Nat.zero_add q)
  | succ w ih =>
    let m := iteratedDelayMap (delayMap g) w
    change m.f (w+1+q) ≫ ((iteratedDelay (degreeDelay B) w).XIsoOfEq (Nat.succ_add w q)).hom ≫
      (iteratedDelayXIso (degreeDelay B) w (q+1)).hom =
      (((iteratedDelay (degreeDelay G) w).XIsoOfEq (Nat.succ_add w q)).hom ≫
        (iteratedDelayXIso (degreeDelay G) w (q+1)).hom) ≫ g.f q
    rw [← Category.assoc,transport_f,Category.assoc,Category.assoc]
    exact congrArg (((iteratedDelay (degreeDelay G) w).XIsoOfEq (Nat.succ_add w q)).hom ≫ ·)
      (ih (delayMap g) (q+1))

theorem iteratedDelay_isZero (G : CochainComplex C ℕ) (w n : ℕ) (hn : n < w) :
    IsZero ((iteratedDelay G w).X n) := by
  induction w generalizing G with
  | zero => omega
  | succ w ih =>
    by_cases h : n < w
    · exact ih (degreeDelay G) h
    · have e : n = w+0 := by omega
      exact (isZero_zero C).of_iso
        ((iteratedDelay G (w+1)).XIsoOfEq e ≪≫ iteratedDelayXIso (degreeDelay G) w 0)

/-- Equality of maps to a delayed complex can be tested on its original
degrees. -/
theorem iteratedDelay_ext {A : CochainComplex C ℕ} {w : ℕ} {f g : A ⟶ iteratedDelay B w}
    (h : ∀ q, f.f (w+q) ≫ (iteratedDelayXIso B w q).hom =
      g.f (w+q) ≫ (iteratedDelayXIso B w q).hom) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n < w
  · exact (iteratedDelay_isZero B w n hn).eq_of_tgt _ _
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    exact (cancel_mono _).mp (h q)

private abbrev emb := ComplexShape.embeddingUpNat

/-- Delay and extension by zero recover the original map after the
opposite shift in integer degrees. -/
theorem iteratedDelayMap_natural (g : G ⟶ B) (w : ℕ) :
    (extendMap (iteratedDelayMap g w) emb)⟦(w:ℤ)⟧' ≫ (shiftIteratedDelayIso B w).hom =
      (shiftIteratedDelayIso G w).hom ≫ extendMap g emb := by
  induction w generalizing G B with
  | zero => exact (shiftFunctorZero _ ℤ).hom.naturality (extendMap g emb)
  | succ w ih =>
    let m := extendMap (iteratedDelayMap (delayMap g) w) emb
    let e (X : CochainComplex C ℕ) := shiftIteratedDelayIso (degreeDelay X) w
    let S := shiftFunctor (CochainComplex C ℤ) (1:ℤ)
    let a := shiftFunctorAdd (CochainComplex C ℤ) (w:ℤ) 1
    change m⟦(w:ℤ)+1⟧' ≫ a.hom.app _ ≫ S.map (e B).hom ≫ (shiftDelayIso B).hom =
      (a.hom.app _ ≫ S.map (e G).hom ≫ (shiftDelayIso G).hom) ≫ extendMap g emb
    rw [← Category.assoc,a.hom.naturality,Category.assoc,Category.assoc,Category.assoc]
    have h : S.map (m⟦(w:ℤ)⟧') ≫ S.map (e B).hom =
        S.map (e G).hom ≫ S.map (extendMap (delayMap g) emb) := by
      rw [← S.map_comp,← S.map_comp]
      exact congrArg S.map (ih (delayMap g))
    erw [← Category.assoc (S.map (m⟦(w:ℤ)⟧')),h,Category.assoc,delayMap_natural]

end
end BinomialPowerSums.UniversalExterior
