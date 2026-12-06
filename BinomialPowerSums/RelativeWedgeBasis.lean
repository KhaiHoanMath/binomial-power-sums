import BinomialPowerSums.RelativeFormFaces
import Mathlib.Algebra.Ring.NonZeroDivisors

/-! # A free basis for the forms vanishing on the cubical boundary

For an increasing wedge, multiply by x(x−1) in each interval direction
absent from the wedge. These weighted wedges are a basis over the polar-open
coordinate ring. The same formula gives a basis after any further
localization and commutes with restriction. Regularity survives localization
without any nonemptiness assumption on the resulting open.
-/

namespace BinomialPowerSums.RelativeFormFaces

open RelativeTopDeRham
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {t c k : ℕ}
variable (B : MvPolynomial (Index t c) K)

private theorem wedgePolynomial_ne_zero (w : Fin k ↪o Fin (t+c)) : wedgePolynomial K w ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  refine mul_ne_zero (MvPolynomial.X_ne_zero _) (sub_ne_zero.mpr ?_)
  intro h
  have hf := congrArg (MvPolynomial.eval (fun _ : Index t c => (0 : K))) h
  simp at hf

/-- The product enforcing the endpoint conditions is a regular element
even if the localization is the zero ring. -/
theorem wedgeFactor_regular (w : Fin k ↪o Fin (t+c)) : IsRegular (wedgeFactor B w) := by
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply IsLocalization.map_nonZeroDivisors_le (Submonoid.powers (polarPolynomial B)) (OpenRing B)
  exact ⟨_,mem_nonZeroDivisors_of_ne_zero (wedgePolynomial_ne_zero (K := K) w),rfl⟩

/-- A further distinguished open of the polar chart is again a polar chart:
clear the denominator of its regular function and remove the numerator as
one more factor of the polar polynomial. -/
def principalPolar (g : OpenRing B) : MvPolynomial (Index t c) K :=
  (IsLocalization.Away.sec (polarPolynomial B) g).1 * B

/-- The identification of the two coordinate rings fixes every original
polynomial coordinate. It also covers an empty further open. -/
def principalPolarEquiv (g : OpenRing B) :
    Localization.Away g ≃ₐ[MvPolynomial (Index t c) K] OpenRing (principalPolar B g) := by
  let P := polarPolynomial B
  let a := (IsLocalization.Away.sec P g).1
  letI : IsLocalization.Away (polarPolynomial (principalPolar B g)) (Localization.Away g) := by
    change IsLocalization.Away ((a * B) * _) (Localization.Away g)
    rw [mul_assoc]
    change IsLocalization.Away (a * P) (Localization.Away g)
    rw [mul_comm a P]
    exact IsLocalization.Away.mul_of_associated P a g (IsLocalization.Away.associated_sec_fst P g)
  exact IsLocalization.algEquiv (Submonoid.powers (polarPolynomial (principalPolar B g))) _ _

@[simp] theorem principalPolarEquiv_coordinate (g : OpenRing B) (i : Index t c) :
    principalPolarEquiv B g (algebraMap (OpenRing B) _ (coordinate B i)) =
      coordinate (principalPolar B g) i := by
  change principalPolarEquiv B g (algebraMap (OpenRing B) _ (algebraMap _ _ (MvPolynomial.X i))) = _
  rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  rfl

private theorem wedgeFactor_principal_ideal (w : Fin k ↪o Fin (t+c)) :
    Ideal.span {wedgeFactor B w} = Finset.univ.inf (fun i : {i // normal w i} =>
      Ideal.span {coordinate B i.val * (coordinate B i.val - 1)}) := by
  ext a
  simp only [Finset.inf_univ_eq_iInf, Ideal.mem_iInf, Ideal.mem_span_singleton, wedgeFactor_dvd_iff]

variable (S : Submonoid (OpenRing B)) (L : Type*) [CommRing L] [Algebra (OpenRing B) L]
variable [loc : IsLocalization S L]

include S loc in
/-- The simultaneous divisibility criterion after further localization. -/
theorem localized_wedgeFactor_dvd_iff (w : Fin k ↪o Fin (t+c)) (a : L) :
    algebraMap (OpenRing B) L (wedgeFactor B w) ∣ a ↔ ∀ i : {i // normal w i},
      algebraMap (OpenRing B) L (coordinate B i.val * (coordinate B i.val - 1)) ∣ a := by
  let F := IsLocalization.mapFrameHom S L
  have h := congrArg (fun I => F I) (wedgeFactor_principal_ideal B w)
  rw [map_finset_inf] at h
  simp only [Finset.inf_univ_eq_iInf, F, IsLocalization.mapFrameHom_apply,
    Ideal.map_span, Set.image_singleton] at h
  rw [← Ideal.mem_span_singleton,h,Ideal.mem_iInf]
  change (∀ i, a ∈ F (Ideal.span {_})) ↔ _
  simp [F,Ideal.map_span,Ideal.mem_span_singleton]

include S loc in
/-- Regularity of the generator after an arbitrary restriction of the affine
chart by localization. -/
theorem localized_wedgeFactor_regular (w : Fin k ↪o Fin (t+c)) :
    IsRegular (algebraMap (OpenRing B) L (wedgeFactor B w)) := by
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply IsLocalization.map_nonZeroDivisors_le S L
  exact ⟨_, isRegular_iff_mem_nonZeroDivisors.mp (wedgeFactor_regular B w), rfl⟩

/-- Relative forms in the localized coordinates, as a module over the
localized coordinate ring itself. -/
def relativeWedgeModule (k : ℕ) : Submodule L (CoordinateForm (t+c) k L) where
  carrier := {a | ∀ (w : Fin k ↪o Fin (t+c)) (j : Fin c),
    (∀ i, w i ≠ finSumFinEquiv (.inr j)) →
      let x := algebraMap (OpenRing B) L (coordinate B (.inr j))
      x * (1-x) ∣ a w}
  zero_mem' _ _ _ := dvd_zero _
  add_mem' hf hg w j hj := dvd_add (hf w j hj) (hg w j hj)
  smul_mem' z _ hf w j hj := dvd_mul_of_dvd_right (hf w j hj) z

include S loc in
theorem mem_relativeWedgeModule_iff (a : CoordinateForm (t+c) k L) :
    a ∈ relativeWedgeModule B L k ↔
      ∀ w, algebraMap (OpenRing B) L (wedgeFactor B w) ∣ a w := by
  simp only [localized_wedgeFactor_dvd_iff B S L]
  have hsgn (x y : L) : x*(1-x) ∣ y ↔ x*(x-1) ∣ y := by
    rw [show x*(1-x) = -(x*(x-1)) by ring, neg_dvd]
  constructor
  · intro ha w i
    obtain ⟨i,hi⟩ := i
    cases i with
    | inl i => exact False.elim hi
    | inr j =>
      rw [map_mul,map_sub,map_one]
      exact (hsgn _ _).mp (ha w j (fun r hr => hi ⟨r,hr⟩))
  · intro ha w j hj
    have hi : normal w (.inr j) := fun ⟨r,hr⟩ => hj r hr
    have h := ha w ⟨_,hi⟩
    rw [map_mul,map_sub,map_one] at h
    exact (hsgn _ _).mpr h

include S loc in
/-- Multiplication of each coordinate wedge by its product of omitted face
equations gives all relative forms, uniquely. -/
def relativeWedgeEquiv (k : ℕ) :
    CoordinateForm (t+c) k L ≃ₗ[L] relativeWedgeModule B L k := by
  let f : CoordinateForm (t+c) k L →ₗ[L] relativeWedgeModule B L k :=
    { toFun := fun a => ⟨fun w => algebraMap _ L (wedgeFactor B w) * a w,
        (mem_relativeWedgeModule_iff B S L _).mpr (fun w => ⟨a w,rfl⟩)⟩
      map_add' := fun f g => Subtype.ext (funext fun w => mul_add _ _ _)
      map_smul' := fun a f => Subtype.ext (funext fun w => mul_left_comm _ _ _) }
  exact LinearEquiv.ofBijective f ⟨fun a b h => funext fun w =>
    (localized_wedgeFactor_regular B S L w).left (congrFun (congrArg Subtype.val h) w),
    fun a => by
      choose g hg using (mem_relativeWedgeModule_iff B S L a.1).mp a.2
      exact ⟨g,Subtype.ext (funext fun w => (hg w).symm)⟩⟩

@[simp] theorem relativeWedgeEquiv_apply (a : CoordinateForm (t+c) k L) (w : Fin k ↪o Fin (t+c)) :
    (relativeWedgeEquiv B S L k a).1 w = algebraMap _ L (wedgeFactor B w) * a w := rfl

/-- The same free basis on each principal open. -/
abbrev principalWedgeEquiv (b : OpenRing B) (k : ℕ) :=
  relativeWedgeEquiv B (Submonoid.powers b) (Localization.Away b) k

/-- The free trivialization is natural for restrictions between localizations:
each regular coefficient and the fixed wedge multiplier restrict together. -/
theorem relativeWedgeEquiv_natural {T : Submonoid (OpenRing B)} {L' : Type*}
    [CommRing L'] [Algebra (OpenRing B) L'] [IsLocalization T L']
    (φ : L →ₐ[OpenRing B] L') (a : CoordinateForm (t+c) k L) (w : Fin k ↪o Fin (t+c)) :
    φ ((relativeWedgeEquiv B S L k a).1 w) =
      (relativeWedgeEquiv B T L' k (fun w => φ (a w))).1 w := by
  simp [relativeWedgeEquiv_apply,φ.commutes]

/-- The module over the chart ring has exactly the face conditions of the
affine relative de Rham complex over the base field. -/
theorem mem_relativeWedgeModule_base (a : CoordinateForm (t+c) k (OpenRing B)) :
    a ∈ relativeWedgeModule B (OpenRing B) k ↔ a ∈ AffineRelativeForms B k := by
  rfl

end

end BinomialPowerSums.RelativeFormFaces
