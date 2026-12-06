import BinomialPowerSums.AffineCechSections
import BinomialPowerSums.AffineRegularDerivation
import BinomialPowerSums.AugmentedCechTotal
import BinomialPowerSums.RelativeCoordinateComplex

/-! # Descent for the affine coordinate de Rham complex

The entries of the augmented double complex are regular differential forms
on actual intersections of a finite distinguished open cover. The vertical
differential differentiates sections on these intersections. Row exactness
and finite diagonal elimination give acyclicity of the augmented total.
-/

namespace BinomialPowerSums.AffineCech

open RelativeTopDeRham AffineRegular
open AlgebraicGeometry TopologicalSpace
noncomputable section

variable {ι R K : Type*} [CommRing R] (f : ι → R) {m : ℕ}

/-- Coefficient arrays of regular forms on the ordered intersections. -/
abbrev Forms (m p q : ℕ) := (Fin q ↪o Fin m) → SectionCochain f p

theorem sectionD_zsmul {p : ℕ} (a : SectionCochain f p) (s : Fin (p+1) → ι) :
    sectionD f a s = ∑ i, (-1 : ℤ) ^ i.val • restrictSection f s i (a (i.removeNth s)) := by
  simp [sectionD, zsmul_eq_mul]

/-- The Čech differential, coefficient by coefficient. -/
def horizontal (p q : ℕ) : Forms f m p q →+ Forms f m (p+1) q where
  toFun a w := sectionD f (a w)
  map_zero' := by funext w s; simp [sectionD]
  map_add' a b := by funext w s; simp [sectionD, mul_add, Finset.sum_add_distrib]

theorem horizontal_sq [Fintype ι] (p q : ℕ) (a : Forms f m p q) :
    horizontal f (p+1) q (horizontal f p q a) = 0 := by
  funext w
  obtain ⟨b, hb⟩ := (sectionsEquiv f p).surjective (a w)
  change sectionD f (sectionD f (a w)) = 0
  rw [← hb, ← sectionsEquiv_d, ← sectionsEquiv_d, differential_squared]
  funext s
  exact map_zero (chartEquiv f s)

variable [Field K] [Algebra K R] (D : Fin m → Derivation K R R)

/-- Exterior differentiation on every open intersection. -/
def vertical (p q : ℕ) : Forms f m p q →+ Forms f m p (q+1) where
  toFun a w s := coordinateD (fun i => sectionDerivationOver (D i) (chart f s)) (fun t => a t s) w
  map_zero' := by
    funext w s
    exact congrFun (map_zero (coordinateD (k := q) (fun i => sectionDerivationOver (D i) (chart f s)))) w
  map_add' a b := by
    funext w s
    exact congrFun (map_add (coordinateD (fun i => sectionDerivationOver (D i) (chart f s)))
      (fun t => a t s) (fun t => b t s)) w

theorem vertical_sq (hD : ∀ i j, Function.Commute (D i) (D j))
    (p q : ℕ) (a : Forms f m p q) : vertical f D p (q+1) (vertical f D p q a) = 0 := by
  funext w s
  exact congrFun (coordinateD_squared _ (fun i j =>
    sectionDerivationOver_commute _ _ (hD i j) (chart f s)) (fun t => a t s)) w

theorem horizontal_vertical (p q : ℕ) (a : Forms f m p q) :
    vertical f D (p+1) q (horizontal f p q a) = horizontal f p (q+1) (vertical f D p q a) := by
  funext w s
  change (∑ j : Fin (q+1), (-1 : ℤ)^j.val •
    sectionDerivationOver (D (w j)) (chart f s) (sectionD f (a (omitDirection w j)) s)) = _
  change _ = sectionD f (fun t => ∑ j : Fin (q+1), (-1 : ℤ)^j.val •
    sectionDerivationOver (D (w j)) (chart f t) (a (omitDirection w j) t)) s
  simp only [sectionD_zsmul, map_sum, map_zsmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm]
  rfl

/-- The vertical differential in the total complex carries the sign of the
Čech degree. -/
def signedVertical (p q : ℕ) : Forms f m p q →+ Forms f m p (q+1) :=
  ((-1 : ℤ)^p) • vertical f D p q

/-- The augmented Čech–de Rham total is acyclic on a finite distinguished
cover. This compares the coordinate de Rham complex of global sections with
its Čech totalization for the frame and differentials specified here. -/
theorem augmented_total_exact [Fintype ι]
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤)
    (hD : ∀ i j, Function.Commute (D i) (D j)) (n q : ℕ)
    (x : CechTotal.Diagonal (Forms f m) (n+1) q)
    (hx : CechTotal.d (Forms f m) (horizontal f) (signedVertical f D) (n+1) q x = 0) :
    ∃ b, CechTotal.d (Forms f m) (horizontal f) (signedVertical f D) n q b = x := by
  apply CechTotal.cocycle_is_boundary (Forms f m) _ _ (horizontal_sq f) _ _ _ _ n q x hx
  · intro p q a
    simp only [signedVertical, AddMonoidHom.zsmul_apply, map_zsmul, vertical_sq f D hD, smul_zero]
  · intro p q a
    change (-1 : ℤ)^(p+1) • (vertical f D (p+1) q (horizontal f p q a)) +
      horizontal f p (q+1) (((-1 : ℤ)^p) • vertical f D p q a) = 0
    rw [map_zsmul, horizontal_vertical, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  · intro q a b e
    funext w
    exact augmentation_injective f cover (congrFun e w)
  · intro p q a e
    obtain ⟨b, hb⟩ := framed_section_cocycle_is_boundary f cover a (congrFun e)
    exact ⟨b, funext hb⟩

/-- The coefficient parameter derivation acts on regular forms on every
intersection, including the augmentation. -/
def parameter (P : Derivation ℤ R R) (p q : ℕ) : Forms f m p q →+ Forms f m p q where
  toFun a w s := sectionDerivation P (chart f s) (a w s)
  map_zero' := by funext w s; exact map_zero _
  map_add' a b := by funext w s; exact map_add _ _ _

theorem parameter_horizontal (P : Derivation ℤ R R) (p q : ℕ) (a : Forms f m p q) :
    parameter f P (p+1) q (horizontal f p q a) = horizontal f p q (parameter f P p q a) := by
  funext w s
  change sectionDerivation P (chart f s) (sectionD f (a w) s) = sectionD f _ s
  simp only [sectionD_zsmul, map_sum, map_zsmul]
  rfl

theorem parameter_vertical (P : Derivation ℤ R R)
    (hP : ∀ i, Function.Commute P ((D i).restrictScalars ℤ)) (p q : ℕ) (a : Forms f m p q) :
    parameter f P p (q+1) (vertical f D p q a) = vertical f D p q (parameter f P p q a) := by
  funext w s
  change sectionDerivation P (chart f s) (∑ j : Fin (q+1), (-1:ℤ)^j.val •
    sectionDerivationOver (D (w j)) (chart f s) (a (omitDirection w j) s)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun v => (-1:ℤ)^j.val • v)
    (sectionDerivation_commute P ((D (w j)).restrictScalars ℤ) (hP (w j)) (chart f s) _)

section PolarOpen
open RelativePeriodAlgebra
variable {t c : ℕ}

/-- The commuting coordinate derivatives on the actual polar open. -/
abbrev polarFrame (B : MvPolynomial (Index t c) K) (i : Fin (t+c)) :=
  fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i)

/-- The finite-standard-cover comparison applies directly to the open
coordinate ring of a period block, for any polar polynomial. -/
theorem polar_augmented_total_exact [Fintype ι] (B : MvPolynomial (Index t c) K)
    (g : ι → OpenRing B) (cover : (⨆ i, PrimeSpectrum.basicOpen (g i)) = ⊤) (n q : ℕ)
    (x : CechTotal.Diagonal (Forms g (t+c)) (n+1) q)
    (hx : CechTotal.d (Forms g (t+c)) (horizontal g) (signedVertical g (polarFrame B)) (n+1) q x = 0) :
    ∃ b, CechTotal.d (Forms g (t+c)) (horizontal g) (signedVertical g (polarFrame B)) n q b = x :=
  augmented_total_exact g (polarFrame B) cover (fun _ _ => fiber_fiber_commute _ _ _) n q x hx

end PolarOpen

end
end BinomialPowerSums.AffineCech
