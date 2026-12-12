import BinomialPowerSums.DerivedBoundaryLeibniz
import BinomialPowerSums.HypercohomologyBoundary

/-! # Extending a graded lift from nonnegative degrees

If the kernel is the signed delay of the quotient, the commutator
takes values in a copy of the quotient itself. We keep this identification
when extending the short exact sequence by zero in negative degrees.
-/
namespace BinomialPowerSums.DerivedBoundary
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex UniversalExterior
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : CochainComplex C ℕ}

private abbrev emb := ComplexShape.embeddingUpNat

/-- Functorial action on the signed right shift. -/
def delayMap {D : CochainComplex C ℕ} (v : A ⟶ D) : degreeDelay A ⟶ degreeDelay D :=
  let m : ∀ n : ℕ, (degreeDelay A).X n ⟶ (degreeDelay D).X n
    | 0 => 0
    | n+1 => v.f n
  CochainComplex.ofHom m (by
    intro n
    cases n with
    | zero =>
      erw [degreeDelay_zero_d A, degreeDelay_zero_d D]
      simp
    | succ n =>
      erw [degreeDelay_succ_d A n, degreeDelay_succ_d D n]
      rw [Preadditive.comp_neg, Preadditive.neg_comp]
      exact congrArg Neg.neg (v.comm n (n+1)))

theorem delayMap_natural {D : CochainComplex C ℕ} (v : A ⟶ D) :
    (extendMap (delayMap v) emb)⟦(1 : ℤ)⟧' ≫ (shiftDelayIso D).hom =
      (shiftDelayIso A).hom ≫ extendMap v emb :=
  shiftDelayIso_naturality _ _ (fun _ => rfl)

private def extendGraded (m : ∀ n : ℕ, B.X n ⟶ B.X n) :
    ∀ i : ℤ, (B.extend emb).X i ⟶ (B.extend emb).X i
  | .ofNat n => (B.extendXIso emb (i:=n) rfl).hom ≫ m n ≫
      (B.extendXIso emb (i:=n) rfl).inv
  | .negSucc _ => 0

private theorem extendGraded_eq (m : ∀ n : ℕ, B.X n ⟶ B.X n) (n : ℕ) :
    extendGraded m (emb.f n) =
      (B.extendXIso emb (i:=n) rfl).hom ≫ m n ≫ (B.extendXIso emb (i:=n) rfl).inv := rfl

variable (f : degreeDelay A ⟶ B) (g : B ⟶ A) (hfg : f ≫ g = 0)
  (v w : A ⟶ A) (m : ∀ n : ℕ, B.X n ⟶ B.X n)

/-- Extension of a graded endomorphism and its differential defect,
allowing independent actions on the kernel and quotient. -/
def extendLift' (u : degreeDelay A ⟶ degreeDelay A)
    (hl : ∀ n, f.f n ≫ m n = u.f n ≫ f.f n)
    (hr : ∀ n, m n ≫ g.f n = g.f n ≫ v.f n)
    (hd : ∀ n, m n ≫ B.d n (n+1) =
      B.d n (n+1) ≫ m (n+1) + g.f n ≫ w.f n ≫ f.f (n+1)) :
    GradedLift ((ShortComplex.mk f g hfg).map (emb.extendFunctor C))
      (extendMap u emb) (extendMap v emb)
      (extendMap w emb ≫ (shiftDelayIso A).inv) where
  m := extendGraded m
  left i := by
    cases i with
    | negSucc n =>
      exact ((degreeDelay A).isZero_extend_X emb _ (fun j => by change (j : ℤ) ≠ _; omega)).eq_of_src _ _
    | ofNat n =>
      change (extendMap f emb).f (emb.f n) ≫ extendGraded m (emb.f n) =
        (extendMap u emb).f (emb.f n) ≫ (extendMap f emb).f (emb.f n)
      rw [extendMap_f f emb (i:=n) rfl, extendMap_f u emb (i:=n) rfl]
      simp only [extendGraded_eq, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (f.f n), hl n]
      simp only [Category.assoc]
  right i := by
    cases i with
    | negSucc n => exact (B.isZero_extend_X emb _ (fun j => by change (j : ℤ) ≠ _; omega)).eq_of_src _ _
    | ofNat n =>
      change extendGraded m (emb.f n) ≫ (extendMap g emb).f (emb.f n) =
        (extendMap g emb).f (emb.f n) ≫ (extendMap v emb).f (emb.f n)
      rw [extendMap_f g emb (i:=n) rfl, extendMap_f v emb (i:=n) rfl]
      simp only [extendGraded_eq, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (m n), hr, Category.assoc]

  defect i := by
    cases i with
    | negSucc n => exact (B.isZero_extend_X emb _ (fun j => by change (j : ℤ) ≠ _; omega)).eq_of_src _ _
    | ofNat n =>
      change extendGraded m (emb.f n) ≫ (B.extend emb).d (emb.f n) (emb.f (n+1)) =
        (B.extend emb).d (emb.f n) (emb.f (n+1)) ≫ extendGraded m (emb.f (n+1)) +
        (extendMap g emb).f (emb.f n) ≫ ((extendMap w emb).f (emb.f n) ≫
          (A.extendXIso emb (i:=n) rfl).hom ≫ ((degreeDelay A).extendXIso emb (i:=n+1) rfl).inv) ≫
            (extendMap f emb).f (emb.f (n+1))
      rw [B.extend_d_eq emb (i:=n) (j:=n+1) rfl rfl, extendMap_f g emb (i:=n) rfl,
        extendMap_f w emb (i:=n) rfl, extendMap_f f emb (i:=n+1) rfl]
      simp only [extendGraded_eq, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (m n), hd]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

/-- It suffices to verify the scalar commutator in each nonnegative
degree of the given complex. -/
def extendLift
    (hl : ∀ n, f.f n ≫ m n = (delayMap v).f n ≫ f.f n)
    (hr : ∀ n, m n ≫ g.f n = g.f n ≫ v.f n)
    (hd : ∀ n, m n ≫ B.d n (n+1) =
      B.d n (n+1) ≫ m (n+1) + g.f n ≫ w.f n ≫ f.f (n+1)) :
    GradedLift ((ShortComplex.mk f g hfg).map (emb.extendFunctor C))
      (extendMap (delayMap v) emb) (extendMap v emb)
      (extendMap w emb ≫ (shiftDelayIso A).inv) :=
  extendLift' f g hfg v w m (delayMap v) hl hr hd

end
end BinomialPowerSums.DerivedBoundary
