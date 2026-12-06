import BinomialPowerSums.RelativeFaceProjectiveAmbient
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The product of projective lines compactifying a torus–cube block

The affine coordinate chart is the product of the standard affine charts
on the projective lines. Adding a coordinate is a fiber product over the
parameter field. This retains the individual coordinate projections, including
at infinity.
-/

namespace BinomialPowerSums.ProjectiveCube
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RelativeTopDeRham ProjectivePolynomialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "A(" n ")" => AffineSpace (Fin n) S
local notation "line" => ambient Unit k
local notation "lineMap" => structureMap (Option Unit) k

private theorem appTop_comp_apply {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    f.appTop (g.appTop x) = (f ≫ g).appTop x := rfl

/-- Splitting off the first coordinate in the functor of points. -/
def splitAffine (n : ℕ) : A(n+1) ≅ pullback (A(n) ↘ S) (AffineSpace Unit S ↘ S) where
  hom := pullback.lift (AffineSpace.reindex Fin.succ S)
    (AffineSpace.reindex (fun _ : Unit => (0 : Fin (n+1))) S) (by simp)
  inv := AffineSpace.homOfVector (pullback.fst _ _ ≫ (A(n) ↘ S))
    (Fin.cases ((pullback.snd (A(n) ↘ S) (AffineSpace Unit S ↘ S)).appTop (AffineSpace.coord S ())) (fun i =>
      (pullback.fst (A(n) ↘ S) (AffineSpace Unit S ↘ S)).appTop (AffineSpace.coord S i)))
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · simp
    · intro i
      cases i using Fin.cases <;>
        simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
          Fin.cases_zero, Fin.cases_succ, Scheme.Hom.id_appTop, CommRingCat.id_apply] <;>
        rw [appTop_comp_apply] <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply AffineSpace.hom_ext
      · simp
      · intro i
        simp
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply AffineSpace.hom_ext
      · simp [pullback.condition]
      · intro i
        cases i
        simp

def oneChart : AffineSpace Unit S ⟶ line :=
  (AffineSpace.SpecIso Unit (.of k)).hom ≫ affineInclusion Unit k

private instance : IsOpenImmersion (oneChart k) := by unfold oneChart; infer_instance

private theorem oneChart_over : oneChart k ≫ lineMap = (AffineSpace Unit S ↘ S) := by
  rw [oneChart, Category.assoc, affineInclusion_over]
  change (AffineSpace.SpecIso Unit (.of k)).hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = _
  rw [← Iso.eq_inv_comp]
  exact (AffineSpace.SpecIso_inv_over (n := Unit) (.of k)).symm

private instance : IsDominant (oneChart k) := by
  let : IsDominant (affineInclusion Unit k) :=
    ⟨(affineInclusion Unit k).opensRange.isOpen.dense (Set.range_nonempty _)⟩
  unfold oneChart
  infer_instance

/-- Density of the product of two dense open charts over a common smooth base. -/
private theorem denseProductChart {X Y X' Y' T : Scheme} (f : X ⟶ T) (g : Y ⟶ T)
    (f' : X' ⟶ T) (g' : Y' ⟶ T) (i : X ⟶ X') (j : Y ⟶ Y')
    [Smooth f'] [Smooth g'] [IsOpenImmersion i] [IsOpenImmersion j]
    [IsDominant i] [IsDominant j] (hi : f ≫ 𝟙 T = i ≫ f') (hj : g ≫ 𝟙 T = j ≫ g') :
    IsDominant (pullback.map f g f' g' i j (𝟙 T) hi hj) := by
  rw [isDominant_iff, DenseRange, Scheme.Pullback.range_map]
  exact (i.denseRange.preimage (pullback.fst f' g').isOpenMap).inter_of_isOpen_left
    (j.denseRange.preimage (pullback.snd f' g').isOpenMap)
    (i.opensRange.isOpen.preimage (pullback.fst f' g').continuous)

/-- A smooth proper product over the field, equipped with its dense standard chart. -/
structure Compactification (n : ℕ) where
  variety : Scheme
  toBase : variety ⟶ S
  proper : IsProper toBase
  smooth : Smooth toBase
  chart : A(n) ⟶ variety
  chart_open : IsOpenImmersion chart
  chart_dense : IsDominant chart
  chart_over : chart ≫ toBase = (A(n) ↘ S)
  axis : Fin n → (variety ⟶ line)
  chart_axis : ∀ i, chart ≫ axis i = AffineSpace.reindex (fun _ : Unit ↦ i) S ≫ oneChart k

attribute [instance] Compactification.proper Compactification.smooth Compactification.chart_open
  Compactification.chart_dense

private def emptyCube : Compactification k 0 where
  variety := S
  toBase := 𝟙 S
  proper := inferInstance
  smooth := inferInstance
  chart := A(0) ↘ S
  chart_open := inferInstance
  chart_dense := inferInstance
  chart_over := by simp
  axis := Fin.elim0
  chart_axis := fun i ↦ Fin.elim0 i

private def nextCube {n : ℕ} (M : Compactification k n) : Compactification k (n+1) where
  variety := pullback M.toBase lineMap
  toBase := pullback.fst _ _ ≫ M.toBase
  proper := inferInstance
  smooth := inferInstance
  chart := (splitAffine k n).hom ≫ pullback.map _ _ M.toBase lineMap M.chart (oneChart k) (𝟙 S)
    (by simp [M.chart_over]) (by simp [oneChart_over])
  chart_open := by infer_instance
  chart_dense := by
    let := denseProductChart (A(n) ↘ S) (AffineSpace Unit S ↘ S) M.toBase lineMap M.chart (oneChart k)
      (by simp [M.chart_over]) (by simp [oneChart_over])
    infer_instance
  chart_over := by
    simp [splitAffine, pullback.map, M.chart_over]
  axis := Fin.cases (pullback.snd _ _) (fun i ↦ pullback.fst _ _ ≫ M.axis i)
  chart_axis := by
    intro i
    cases i using Fin.cases with
    | zero => simp [splitAffine, pullback.map]
    | succ i =>
      simp only [Fin.cases_succ, Category.assoc, splitAffine, pullback.map,
        pullback.lift_fst_assoc, M.chart_axis]
      rw [← Category.assoc]
      congr 1
      apply AffineSpace.hom_ext <;> simp

/-- The n-fold fiber product of projective lines over k. -/
def model : (n : ℕ) → Compactification k n
  | 0 => emptyCube k
  | n+1 => nextCube k (model n)

/-- The dense inclusion of a principal open in the product compactification on
its own coordinates. The equivalence records the order of the factors. -/
def principalInclusion {σ : Type} {n : ℕ} (e : Fin n ≃ σ) (p : MvPolynomial σ k) :
    Spec (.of (Localization.Away p)) ⟶ (model k n).variety :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away p))) ≫
    Spec.map (MvPolynomial.renameEquiv k e).toRingEquiv.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso (Fin n) (.of k)).inv ≫ (model k n).chart

instance {σ : Type} {n : ℕ} (e : Fin n ≃ σ) (p : MvPolynomial σ k) :
    IsOpenImmersion (principalInclusion k e p) := by unfold principalInclusion; infer_instance

theorem dominant_principalInclusion {σ : Type} {n : ℕ} (e : Fin n ≃ σ) {p : MvPolynomial σ k}
    (hp : p ≠ 0) : IsDominant (principalInclusion k e p) := by
  let : IsDomain (Localization.Away p) := Localization.Away.isDomain hp
  let f := Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial σ k) (Localization.Away p)))
  let : IsDominant f := ⟨f.opensRange.isOpen.dense (Set.range_nonempty _)⟩
  unfold principalInclusion
  infer_instance

theorem principalInclusion_over {σ : Type} {n : ℕ} (e : Fin n ≃ σ) (p : MvPolynomial σ k) :
    principalInclusion k e p ≫ (model k n).toBase =
      Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away p))) := by
  simp only [principalInclusion, Category.assoc, Compactification.chart_over,
    AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a ↦ congrArg (algebraMap _ (Localization.Away p))
    ((MvPolynomial.renameEquiv k e).commutes a)

/-- The two cube endpoints as sections of the projective line. -/
def endpoint (b : Bool) : S ⟶ line :=
  AffineSpace.homOfVector (𝟙 S) (fun _ : Unit ↦ if b then 1 else 0) ≫ oneChart k

theorem endpoint_over (b : Bool) : endpoint k b ≫ lineMap = 𝟙 S := by
  simp [endpoint, oneChart_over]

instance (b : Bool) : IsClosedImmersion (endpoint k b) :=
  isClosedImmersion_of_comp_eq_id _ _ (endpoint_over k b)

/-- The zero and unit sections have no common point over any nonempty test scheme. -/
theorem distinct_endpoints {T : Scheme} [Nonempty T] (f g : T ⟶ S) :
    f ≫ endpoint k false ≠ g ≫ endpoint k true := by
  intro h
  simp only [endpoint, ← Category.assoc, cancel_mono] at h
  have h' := congrArg (fun a : T ⟶ AffineSpace Unit S ↦ a.appTop (AffineSpace.coord S ())) h
  have : Nonempty (⊤ : T.Opens) := ⟨⟨Classical.choice (inferInstance : Nonempty T), trivial⟩⟩
  simp at h'

theorem axis_smooth_proper : ∀ n (i : Fin n),
    Smooth ((model k n).axis i) ∧ IsProper ((model k n).axis i)
  | 0, i => Fin.elim0 i
  | n+1, i => by
    cases i using Fin.cases with
    | zero =>
      change Smooth (pullback.snd (model k n).toBase lineMap) ∧ IsProper (pullback.snd (model k n).toBase lineMap)
      exact ⟨inferInstance, inferInstance⟩
    | succ i =>
      obtain ⟨_, _⟩ := axis_smooth_proper n i
      change Smooth (pullback.fst (model k n).toBase lineMap ≫ (model k n).axis i) ∧
        IsProper (pullback.fst (model k n).toBase lineMap ≫ (model k n).axis i)
      exact ⟨inferInstance, inferInstance⟩

/-- The closed face with coordinate i equal to b, including its points at infinity. -/
def face {n : ℕ} (i : Fin n) (b : Bool) : Scheme :=
  pullback ((model k n).axis i) (endpoint k b)

def faceInclusion {n : ℕ} (i : Fin n) (b : Bool) : face k i b ⟶ (model k n).variety :=
  pullback.fst _ _

instance {n : ℕ} (i : Fin n) (b : Bool) : IsClosedImmersion (faceInclusion k i b) := by
  unfold faceInclusion
  infer_instance

/-- Each individual closed face is smooth and proper over the parameter field. -/
theorem face_smooth_proper {n : ℕ} (i : Fin n) (b : Bool) :
    Smooth (pullback.snd ((model k n).axis i) (endpoint k b)) ∧
    IsProper (pullback.snd ((model k n).axis i) (endpoint k b)) := by
  obtain ⟨_, _⟩ := axis_smooth_proper k n i
  exact ⟨inferInstance, inferInstance⟩

/-- Distinct endpoints of the same cube coordinate have empty scheme-theoretic intersection. -/
theorem opposite_faces_empty {n : ℕ} (i : Fin n) :
    IsEmpty (pullback (faceInclusion k i false) (faceInclusion k i true) : Scheme) := by
  classical
  apply not_nonempty_iff.mp
  intro h
  let T := pullback (faceInclusion k i false) (faceInclusion k i true)
  let f : T ⟶ face k i false := pullback.fst _ _
  let g : T ⟶ face k i true := pullback.snd _ _
  apply distinct_endpoints k (f ≫ pullback.snd _ _) (g ≫ pullback.snd _ _)
  have h₀ := pullback.condition (f := (model k n).axis i) (g := endpoint k false)
  have h₁ := pullback.condition (f := (model k n).axis i) (g := endpoint k true)
  have hf : f ≫ faceInclusion k i false = g ≫ faceInclusion k i true := pullback.condition
  simpa only [Category.assoc, faceInclusion, ← h₀, ← h₁] using congrArg (fun a ↦ a ≫ (model k n).axis i) hf

end
end BinomialPowerSums.ProjectiveCube
