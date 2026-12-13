import BinomialPowerSums.IteratedDegreeDelayMap

/-! # A left insertion of degree one under a signed delay

The delayed map on the quotient is unchanged. The map from the delayed
kernel acquires one minus sign per step, since a new initial one-form
passes each of the preceding logarithmic differentials. -/

namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory Limits DerivedBoundary HomologicalComplex
open scoped ZeroObject
variable {C : Type*} [Category* C] [Abelian C] {G B F A : CochainComplex C ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Delay the kernel or take the kernel of the delayed complex. -/
def iteratedDelayKernelIso (G : CochainComplex C ℕ) (w : ℕ) :
    degreeDelay (iteratedDelay G w) ≅ iteratedDelay (degreeDelay G) w := by
  induction w generalizing G with
  | zero => exact Iso.refl _
  | succ w ih => exact ih (degreeDelay G)

private theorem delay_transport (G : CochainComplex C ℕ) {i j : ℕ} (h : i = j) :
    ((degreeDelay G).XIsoOfEq (congrArg Nat.succ h)).hom = (G.XIsoOfEq h).hom := by
  subst j
  rfl

private theorem kernel_transport (g : G ⟶ B) {i j : ℕ} (h : i = j) :
    g.f i ≫ (B.XIsoOfEq h).hom = (G.XIsoOfEq h).hom ≫ g.f j := by
  subst j
  simp

@[reassoc]
theorem iteratedDelayKernelIso_f (G : CochainComplex C ℕ) (w q : ℕ) :
    (iteratedDelayKernelIso G w).hom.f (w+q+1) ≫
      (iteratedDelayXIso (degreeDelay G) w (q+1)).hom = (iteratedDelayXIso G w q).hom := by
  induction w generalizing G q with
  | zero =>
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    exact delay_transport G (Nat.zero_add q)
  | succ w ih =>
    let m := (iteratedDelayKernelIso (degreeDelay G) w).hom
    let h := Nat.succ_add w (q+1)
    change m.f _ ≫ ((iteratedDelay (degreeDelay (degreeDelay G)) w).XIsoOfEq h).hom ≫
      (iteratedDelayXIso (degreeDelay (degreeDelay G)) w (q+2)).hom =
      ((iteratedDelay (degreeDelay G) w).XIsoOfEq (Nat.succ_add w q)).hom ≫
      (iteratedDelayXIso (degreeDelay G) w (q+1)).hom
    rw [← Category.assoc,kernel_transport,Category.assoc]
    exact congrArg (((degreeDelay (iteratedDelay (degreeDelay G) w)).XIsoOfEq h).hom ≫ ·)
      (ih (degreeDelay G) (q+1)) |>.trans
        (congrArg (· ≫ (iteratedDelayXIso (degreeDelay G) w (q+1)).hom)
          (delay_transport (iteratedDelay (degreeDelay G) w) (Nat.succ_add w q)))

/-- The sign is attached to the inclusion so the quotient and its
delayed kernel use the same residue comparison. -/
def iteratedDelayInsert (g : degreeDelay G ⟶ B) (w : ℕ) :
    degreeDelay (iteratedDelay G w) ⟶ iteratedDelay B w :=
  (-1:ℤ)^w • ((iteratedDelayKernelIso G w).hom ≫ iteratedDelayMap g w)

theorem iteratedDelayInsert_f (g : degreeDelay G ⟶ B) (w q : ℕ) :
    (iteratedDelayInsert g w).f (w+q+1) ≫ (iteratedDelayXIso B w (q+1)).hom =
      (-1:ℤ)^w • ((iteratedDelayXIso G w q).hom ≫ g.f (q+1)) := by
  rw [iteratedDelayInsert,zsmul_f_apply,HomologicalComplex.comp_f,
    Preadditive.zsmul_comp,Category.assoc]
  erw [iteratedDelayMap_f g w (q+1),← Category.assoc,iteratedDelayKernelIso_f G w q]

/-- A commuting square in all surviving degrees gives a cochain square
for the right arrow of the exact sequence. -/
theorem iteratedDelay_project_comm {w : ℕ} (e : F ≅ iteratedDelay G w)
    (a : A ≅ iteratedDelay B w) (f : A ⟶ F) (g : B ⟶ G)
    (h : ∀ q, f.f (w+q) ≫ e.hom.f (w+q) ≫ (iteratedDelayXIso G w q).hom =
      a.hom.f (w+q) ≫ (iteratedDelayXIso B w q).hom ≫ g.f q) :
    f ≫ e.hom = a.hom ≫ iteratedDelayMap g w := by
  apply iteratedDelay_ext
  intro q
  rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,Category.assoc,Category.assoc,
    iteratedDelayMap_f,h]

private theorem zero_source {w : ℕ} (e : F ≅ iteratedDelay G w) :
    IsZero ((degreeDelay F).X (w+0)) := by
  cases w with
  | zero => exact isZero_zero _
  | succ w =>
    exact (iteratedDelay_isZero G (w+1) w (Nat.lt_succ_self _)).of_iso
      ((HomologicalComplex.eval _ _ w).mapIso e)

/-- A signed identity on all surviving terms gives a cochain square
for the left arrow, including the degree in which its source vanishes. -/
theorem iteratedDelay_insert_comm {w : ℕ} (e : F ≅ iteratedDelay G w)
    (a : A ≅ iteratedDelay B w) (f : degreeDelay F ⟶ A) (g : degreeDelay G ⟶ B)
    (h : ∀ q, f.f (w+q+1) ≫ a.hom.f (w+q+1) ≫ (iteratedDelayXIso B w (q+1)).hom =
      (-1:ℤ)^w • (e.hom.f (w+q) ≫ (iteratedDelayXIso G w q).hom ≫ g.f (q+1))) :
    f ≫ a.hom = delayMap e.hom ≫ iteratedDelayInsert g w := by
  apply iteratedDelay_ext
  intro q
  cases q with
  | zero => exact (zero_source e).eq_of_src _ _
  | succ q =>
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,Category.assoc,Category.assoc]
    erw [iteratedDelayInsert_f g w q, Preadditive.comp_zsmul]
    exact h q

end
end BinomialPowerSums.UniversalExterior
