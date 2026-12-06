import BinomialPowerSums.RelativeFaceKernels
import BinomialPowerSums.RelativeCoordinateComplex
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-! # Extending compatible facet forms across the polar-open cube

For a basis wedge, only the interval variables absent from that wedge have
nonzero tangential restriction. Treat the other variables as coefficients and
apply the localized cubical resolution in precisely those normal variables.
The original polar polynomial is carried through this change of coordinates.
-/

namespace BinomialPowerSums.RelativeFormFaces

open RelativeTopDeRham RelativeFaces
noncomputable section

variable {t c k : ℕ} {K : Type*} [Field K]

/-- The interval directions absent from this wedge. -/
def normal (w : Fin k ↪o Fin (t+c)) : Index t c → Prop
  | .inl _ => False
  | .inr j => finSumFinEquiv (.inr j) ∉ Set.range w

noncomputable instance normalDecidable (w : Fin k ↪o Fin (t+c)) : DecidablePred (normal w) :=
  Classical.decPred _

private abbrev normals (w : Fin k ↪o Fin (t+c)) := Fintype.card {i // normal w i}

private abbrev CoeffRing (K : Type*) [Field K] (w : Fin k ↪o Fin (t+c)) :=
  MvPolynomial {i // ¬ normal w i} K

/-- Reorder variables into the normal directions not occurring in the
wedge and the remaining coefficient variables. -/
def wedgeEquiv (w : Fin k ↪o Fin (t+c)) :
    MvPolynomial (Index t c) K ≃+* row (CoeffRing K w) (normals w) 0 :=
  let e := (Equiv.sumCompl (normal w)).symm.trans
    (Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _))
  ((MvPolynomial.renameEquiv K e).toRingEquiv.trans (MvPolynomial.sumAlgEquiv K _ _).toRingEquiv).trans
    (ambientEquiv _ _)

private abbrev ambient (K : Type*) [Field K] (w : Fin k ↪o Fin (t+c)) :=
  row (CoeffRing K w) (normals w) 0

private abbrev polar (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) :=
  wedgeEquiv w (polarPolynomial B)

private abbrev denominators (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) :=
  Submonoid.powers (polar B w)

private def openEquiv (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) :
    OpenRing B ≃+* Localization.Away (polar B w) :=
  IsLocalization.ringEquivOfRingEquiv (M:=Submonoid.powers (polarPolynomial B))
    (T:=denominators B w) _ _ (wedgeEquiv w) (Submonoid.map_powers _ _)

/-- Degree one of the cubical resolution contains all contributing facets.
Its next differential compares all pairs of facet restrictions along their
intersections. -/
abbrev Matching (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) :=
  LinearMap.ker (localizedDifferential (CoeffRing K w) (normals w) 1 (denominators B w))

private def componentRestriction (B : MvPolynomial (Index t c) K)
    (w : Fin k ↪o Fin (t+c)) (a : OpenRing B) : Matching B w := by
  let S := denominators B w
  let R : Type _ := ambient K w
  let u := (IsLocalizedModule.iso (M:=R) S (Algebra.linearMap R (Localization.Away (polar B w)))).symm (openEquiv B w a)
  let d := localizedDifferential (CoeffRing K w) (normals w) 0 S
  exact ⟨d u, (localized_exact (CoeffRing K w) (normals w) 0 S (d u)).mpr ⟨u,rfl⟩⟩

private theorem componentRestriction_surjective (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) :
    Function.Surjective (componentRestriction B w) := by
  intro f
  let S := denominators B w
  let R : Type _ := ambient K w
  let e := IsLocalizedModule.iso (M:=R) S (Algebra.linearMap R (Localization.Away (polar B w)))
  obtain ⟨u,hu⟩ := (localized_exact (CoeffRing K w) (normals w) 0 S f.val).mp f.prop
  refine ⟨(openEquiv B w).symm (e u), Subtype.ext ?_⟩
  change localizedDifferential _ _ _ _ (e.symm (openEquiv B w ((openEquiv B w).symm (e u)))) = _
  rw [RingEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  exact hu

/-- Restriction in every form degree to the compatible cubical facet data
for each coordinate wedge. -/
def restriction (B : MvPolynomial (Index t c) K) (a : CoordinateForm (t+c) k (OpenRing B)) :
    (w : Fin k ↪o Fin (t+c)) → Matching B w :=
  fun w => componentRestriction B w (a w)

/-- Every family of tangential facet coefficients agreeing on all pairwise
intersections extends to a form on the original polar-open coordinate ring.
The assertion includes all wedge degrees and all choices of denominator. -/
theorem restriction_surjective (B : MvPolynomial (Index t c) K) (k : ℕ) :
    Function.Surjective (restriction (k:=k) B) :=
  Function.Surjective.piMap (fun w => componentRestriction_surjective B w)

private theorem wedge_normal (w : Fin k ↪o Fin (t+c)) (i : {i // normal w i}) :
    wedgeEquiv (K:=K) w (MvPolynomial.X i.1) =
      ambientEquiv (CoeffRing K w) (normals w) (MvPolynomial.X (Fintype.equivFin _ i)) := by
  change ambientEquiv _ _ ((MvPolynomial.sumAlgEquiv K _ _)
    ((MvPolynomial.renameEquiv K _) (MvPolynomial.X i.1))) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change ambientEquiv _ _ ((MvPolynomial.sumAlgEquiv K _ _)
    (MvPolynomial.X ((Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _))
      ((Equiv.sumCompl (normal w)).symm i.1)))) = _
  rw [Equiv.sumCompl_symm_apply_pos, Equiv.sumCongr_apply, Sum.map_inl, MvPolynomial.sumAlgEquiv_X_inl]

private theorem openEquiv_factor (B : MvPolynomial (Index t c) K)
    (w : Fin k ↪o Fin (t+c)) (i : {i // normal w i}) :
    openEquiv B w (coordinate B i.1 * (coordinate B i.1 - 1)) =
      algebraMap _ _ (axis (CoeffRing K w) (normals w) (Fintype.equivFin _ i)) := by
  have hx : openEquiv B w (coordinate B i.1) = algebraMap _ _ (wedgeEquiv w (MvPolynomial.X i.1)) :=
    IsLocalization.ringEquivOfRingEquiv_eq _ _
  rw [map_mul,map_sub,map_one,hx,wedge_normal]
  simp [axis]

/-- The product of the two endpoint equations in each interval direction
omitted from a coordinate wedge, with the convention x(x−1). -/
def wedgePolynomial (K : Type*) [Field K] (w : Fin k ↪o Fin (t+c)) : MvPolynomial (Index t c) K :=
  ∏ i : {i // normal w i}, MvPolynomial.X i.val * (MvPolynomial.X i.val - 1)

/-- The relative coefficient of the corresponding basis wedge on the polar open. -/
def wedgeFactor (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) : OpenRing B :=
  algebraMap _ _ (wedgePolynomial K w)

theorem wedgeFactor_eq_prod (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) :
    wedgeFactor B w = ∏ i : {i // normal w i}, coordinate B i.val * (coordinate B i.val - 1) := by
  simp [wedgeFactor,wedgePolynomial,coordinate,map_prod]

private theorem openEquiv_boundary (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) :
    openEquiv B w (wedgeFactor B w) =
      algebraMap _ _ (boundary (CoeffRing K w) (normals w)) := by
  rw [wedgeFactor_eq_prod, map_prod]
  simp only [openEquiv_factor, ← map_prod]
  apply congrArg (algebraMap _ _)
  rw [← ambientEquiv_boundary]
  simp only [map_prod,axis]
  exact (Fintype.equivFin {i // normal w i}).prod_comp (fun j : Fin (normals w) =>
    ambientEquiv (CoeffRing K w) (normals w) (MvPolynomial.X j * (MvPolynomial.X j - 1)))

/-- The simultaneous endpoint conditions on a wedge coefficient generate
one principal ideal, also when the polar open is empty. -/
theorem wedgeFactor_dvd_iff (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) (a : OpenRing B) :
    wedgeFactor B w ∣ a ↔ ∀ i : {i // normal w i}, coordinate B i.val * (coordinate B i.val - 1) ∣ a := by
  let f := openEquiv B w
  have h (x : OpenRing B) : x ∣ a ↔ f x ∣ f a := by
    constructor
    · exact f.toRingHom.map_dvd
    · intro hy
      simpa using f.symm.toRingHom.map_dvd hy
  simp only [h, f,openEquiv_boundary,openEquiv_factor]
  rw [localized_boundary_dvd_iff (CoeffRing K w) (normals w) (denominators B w),
    (Fintype.equivFin {i // normal w i}).surjective.forall]


private theorem componentRestriction_zero_iff (B : MvPolynomial (Index t c) K)
    (w : Fin k ↪o Fin (t+c)) (a : OpenRing B) :
    componentRestriction B w a = 0 ↔ ∀ j : Fin c, (∀ r : Fin k, w r ≠ finSumFinEquiv (.inr j)) →
      coordinate B (.inr j) * (1-coordinate B (.inr j)) ∣ a := by
  let S := denominators B w
  let L := Localization.Away (polar B w)
  have hz : componentRestriction B w a = 0 ↔ ∀ i : Fin (normals w),
      algebraMap _ L (axis (CoeffRing K w) (normals w) i) ∣ openEquiv B w a := by
    rw [Subtype.ext_iff]
    exact localized_differential_zero_iff (CoeffRing K w) (normals w) S L _
  rw [hz, (Fintype.equivFin {i // normal w i}).surjective.forall]
  have hd (i : {i // normal w i}) : algebraMap _ L (axis (CoeffRing K w) (normals w) (Fintype.equivFin _ i)) ∣
      openEquiv B w a ↔ coordinate B i.1 * (1-coordinate B i.1) ∣ a := by
    rw [← openEquiv_factor]
    have h : coordinate B i.1 * (1-coordinate B i.1) = -(coordinate B i.1 * (coordinate B i.1 - 1)) := by ring
    rw [h, neg_dvd]
    constructor
    · intro hy
      simpa using (openEquiv B w).symm.toRingHom.map_dvd hy
    · exact (openEquiv B w).toRingHom.map_dvd
  simp only [hd]
  constructor
  · intro h j hj
    exact h ⟨.inr j, fun ⟨r,hr⟩ => hj r hr⟩
  · intro h i
    obtain ⟨i,hi⟩ := i
    cases i with
    | inl i => exact False.elim hi
    | inr j => exact h j (fun r hr => hi ⟨r,hr⟩)

/-- The common kernel of all tangential facet restrictions is exactly the
coordinate de Rham submodule of forms vanishing on the divisor. -/
theorem restriction_zero_iff (B : MvPolynomial (Index t c) K)
    (a : CoordinateForm (t+c) k (OpenRing B)) :
    restriction B a = 0 ↔ a ∈ AffineRelativeForms B k := by
  constructor
  · intro h w
    exact (componentRestriction_zero_iff B w (a w)).mp (congrFun h w)
  · exact fun h => funext (fun w => (componentRestriction_zero_iff B w (a w)).mpr (h w))

private def scalar (_B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) : K →+* ambient K w :=
  (wedgeEquiv w).toRingHom.comp MvPolynomial.C

/-- Base-field scalars act on each matching space through the constant
polynomials of the original ambient ring. -/
scoped instance matchingModule (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) :
    Module K (Matching B w) := Module.compHom _ (scalar B w)

private theorem openEquiv_base (B : MvPolynomial (Index t c) K) (w : Fin k ↪o Fin (t+c)) (z : K) :
    openEquiv B w (algebraMap K (OpenRing B) z) =
      algebraMap (ambient K w) (Localization.Away (polar B w)) (scalar B w z) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Index t c) K) (OpenRing B)]
  exact IsLocalization.ringEquivOfRingEquiv_eq _ _

/-- Simultaneous tangential restriction as a linear map over the coefficient
field. -/
def restrictionLinear (B : MvPolynomial (Index t c) K) (k : ℕ) :
    CoordinateForm (t+c) k (OpenRing B) →ₗ[K] ((w : Fin k ↪o Fin (t+c)) → Matching B w) where
  toFun := restriction B
  map_add' a b := by
    funext w
    apply Subtype.ext
    let e := IsLocalizedModule.iso (denominators B w)
      (Algebra.linearMap (ambient K w) (Localization.Away (polar B w)))
    let d := localizedDifferential (CoeffRing K w) (normals w) 0 (denominators B w)
    change d (e.symm (openEquiv B w (a w+b w))) = d (e.symm (openEquiv B w (a w))) + d (e.symm (openEquiv B w (b w)))
    simp
  map_smul' z a := by
    funext w
    apply Subtype.ext
    let e := IsLocalizedModule.iso (denominators B w)
      (Algebra.linearMap (ambient K w) (Localization.Away (polar B w)))
    let d := localizedDifferential (CoeffRing K w) (normals w) 0 (denominators B w)
    change d (e.symm (openEquiv B w (z • a w))) = (scalar B w z) • d (e.symm (openEquiv B w (a w)))
    rw [Algebra.smul_def, map_mul, openEquiv_base, ← Algebra.smul_def, map_smul, map_smul]

private def firstIso {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (f : V →ₗ[K] W) (I : Submodule K V) (h : I = LinearMap.ker f) (hs : Function.Surjective f) :
    (V ⧸ I) ≃ₗ[K] W :=
  (Submodule.quotEquivOfEq _ _ h).trans (f.quotKerEquivOfSurjective hs)

private theorem kernelLinear (B : MvPolynomial (Index t c) K) (k : ℕ) :
    AffineRelativeForms B k = LinearMap.ker (restrictionLinear B k) := by
  apply SetLike.ext
  intro a
  change a ∈ AffineRelativeForms B k ↔ restriction B a = 0
  exact (restriction_zero_iff B a).symm

private theorem surjectiveLinear (B : MvPolynomial (Index t c) K) (k : ℕ) :
    Function.Surjective (restrictionLinear B k) := by
  change Function.Surjective (restriction (k:=k) B)
  exact restriction_surjective B k

/-- Quotienting ambient forms by forms vanishing on every face gives the
compatible forms on the union of the facets in each degree. -/
def matchingEquiv (B : MvPolynomial (Index t c) K) (k : ℕ) :
    (CoordinateForm (t+c) k (OpenRing B) ⧸ AffineRelativeForms B k) ≃ₗ[K]
      ((w : Fin k ↪o Fin (t+c)) → Matching B w) :=
  firstIso (K:=K) (V:=CoordinateForm (t+c) k (OpenRing B)) (W:=(w : Fin k ↪o Fin (t+c)) → Matching B w) (restrictionLinear B k) (AffineRelativeForms B k) (kernelLinear B k) (surjectiveLinear B k)

@[simp] theorem matchingEquiv_mk (B : MvPolynomial (Index t c) K)
    (a : CoordinateForm (t+c) k (OpenRing B)) :
    matchingEquiv B k ((AffineRelativeForms B k).mkQ a) = restrictionLinear B k a := rfl
end
end BinomialPowerSums.RelativeFormFaces
