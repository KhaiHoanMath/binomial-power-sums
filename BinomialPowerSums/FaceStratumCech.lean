import BinomialPowerSums.FaceStratumDeRham
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.TotalComplex

/-! # The augmented Čech–de Rham double complex of the cubical boundary

A tuple of facets determines their scheme-theoretic intersection in the polar
open. In bidegree `(p,k)` we take the product of the degree-`k` forms on the
intersections of `p` distinct facets. The empty tuple is the ambient term.
The Čech differential is the signed sum of the actual quotient restrictions.
It commutes with exterior differentiation and with the parameter connection.
-/

namespace BinomialPowerSums.FaceStratumCech

open RelativeTopDeRham RelativePeriodAlgebra FaceStratumDeRham CategoryTheory

noncomputable section

variable {K : Type*} [Field K] {t c : ℕ}
variable (B : MvPolynomial (Index t c) K)

/-- The two endpoints of each interval are consecutive in this ordering. -/
def facet (c : ℕ) : Fin (c * 2) ≃ Fin c × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

abbrev Tuple (c p : ℕ) := Fin p ↪o Fin (c * 2)

/-- Equations defining the intersection indexed by an increasing tuple. -/
def faces {p : ℕ} (s : Tuple c p) : Set (Fin c × Bool) :=
  Set.range fun i => facet c (s i)

private theorem omit_subset {p : ℕ} (s : Tuple c (p+1)) (i : Fin (p+1)) :
    faces (omitDirection s i) ⊆ faces s := by
  rintro _ ⟨j, rfl⟩
  exact ⟨i.succAbove j, rfl⟩

/-- Products include the ambient term in degree zero. An intersection with
incompatible endpoint equations has zero coordinate ring. -/
abbrev Cochain (p k : ℕ) := (s : Tuple c p) → Form B (faces s) k

/-- Alternating restriction along the codimension-one inclusions of faces. -/
def δ (p k : ℕ) : Cochain B p k →ₗ[K] Cochain B (p+1) k :=
  LinearMap.pi fun s => ∑ i : Fin (p+1), (-1 : ℤ)^i.val •
    (restrict B (omit_subset s i) k).comp (LinearMap.proj (omitDirection s i))

theorem δ_apply {p k : ℕ} (a : Cochain B p k) (s : Tuple c (p+1)) :
    δ B p k a s = ∑ i : Fin (p+1), (-1 : ℤ)^i.val •
      restrict B (omit_subset s i) k (a (omitDirection s i)) := by
  simp [δ, LinearMap.sum_apply]

private theorem omit_swap {p : ℕ} (s : Tuple c (p+2)) (i j : Fin (p+1)) (hij : i ≤ j) :
    omitDirection (omitDirection s i.castSucc) j = omitDirection (omitDirection s j.succ) i := by
  apply DFunLike.ext
  intro l
  change j.removeNth (i.castSucc.removeNth (fun a => s a)) l =
    i.removeNth (j.succ.removeNth (fun a => s a)) l
  rw [Fin.removeNth_removeNth_eq_swap]
  simp [Fin.predAbove, not_lt_of_ge hij, Fin.succAbove]

private theorem same_restriction {p q k : ℕ} (a : Cochain B p k) (s : Tuple c q)
    {u v : Tuple c p} (h : u = v) (hu : faces u ⊆ faces s) (hv : faces v ⊆ faces s) :
    restrict B hu k (a u) = restrict B hv k (a v) := by
  subst v
  rfl

/-- Each doubly omitted face occurs twice with opposite signs. -/
theorem δ_squared (p k : ℕ) (a : Cochain B p k) : δ B (p+1) k (δ B p k a) = 0 := by
  funext s
  simp only [δ_apply, map_sum, map_zsmul, Finset.smul_sum,
    Fin.sum_sum_eq_sum_triangle_add, Fin.val_castSucc, Fin.val_succ,
    restrict_comp, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ici] at hj
  rw [same_restriction B a s (omit_swap s i j hj) _ _]
  simp only [pow_succ, mul_neg, mul_one, neg_smul]
  rw [smul_comm]
  exact add_neg_cancel _

/-- Exterior differential, component by component. -/
def vert (p k : ℕ) : Cochain B p k →ₗ[K] Cochain B p (k+1) :=
  LinearMap.pi fun s => (d B (faces s) k).comp (LinearMap.proj s)

theorem vert_squared (p k : ℕ) (a : Cochain B p k) : vert B p (k+1) (vert B p k a) = 0 :=
  funext fun s => d_squared B (faces s) (a s)

/-- Čech and exterior differentials commute before the total-complex sign. -/
theorem δ_vert (p k : ℕ) (a : Cochain B p k) :
    δ B p (k+1) (vert B p k a) = vert B (p+1) k (δ B p k a) := by
  funext s
  change δ B p (k+1) (vert B p k a) s = d B (faces s) k (δ B p k a s)
  rw [δ_apply, δ_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, ← restrict_d]
  rfl

/-- Ambient forms provide the augmentation in Čech degree zero. -/
def ambient (k : ℕ) : CoordinateForm (t+c) k (OpenRing B) →ₗ[K] Cochain B 0 k :=
  LinearMap.pi fun s => pullback B (faces s) k

private def emptyTuple : Tuple c 0 :=
  OrderEmbedding.ofStrictMono Fin.elim0 (fun i => Fin.elim0 i)

private theorem faces_empty (s : Tuple c 0) : faces s = ∅ := by
  simp [faces]

/-- There is only the ambient stratum in Čech degree zero, with no equations
on its coefficient ring and no normal differential to discard. -/
theorem ambient_bijective (k : ℕ) : Function.Bijective (ambient B k) := by
  let s : Tuple c 0 := emptyTuple
  constructor
  · intro a b h
    funext w
    have hw : ∀ i, Tangent (faces s) (w i) := by simp [faces_empty, Tangent]
    have eq := congrFun (congrFun h s) (⟨w,hw⟩ : TangentWedge (faces s) k)
    change Ideal.Quotient.mk (faceIdeal B (faces s)) (a w) =
      Ideal.Quotient.mk (faceIdeal B (faces s)) (b w) at eq
    have hm := Ideal.Quotient.eq.mp eq
    rwa [faces_empty s, faceIdeal, Set.image_empty, Ideal.span_empty, Submodule.mem_bot, sub_eq_zero] at hm
  · intro a
    obtain ⟨v,hv⟩ := pullback_surjective B (faces s) k (a s)
    refine ⟨v, ?_⟩
    funext w
    have h : w = s := DFunLike.ext _ _ (fun i => Fin.elim0 i)
    subst w
    exact hv

/-- A one-element tuple imposes just its facet equation. -/
theorem faces_one (s : Tuple c 1) : faces s = {facet c (s 0)} := by
  ext e
  simp [faces, Subsingleton.elim _ (0 : Fin 1)]

/-- The singleton tuple belonging to a given facet. -/
def oneFacet (e : Fin c × Bool) : Tuple c 1 :=
  OrderEmbedding.ofStrictMono (fun _ => (facet c).symm e) (fun i j hij => by
    rw [Subsingleton.elim i j] at hij
    exact (lt_irrefl _ hij).elim)

@[simp] theorem faces_oneFacet (e : Fin c × Bool) : faces (oneFacet e) = {e} := by
  rw [faces_one]
  change {(facet c) ((facet c).symm e)} = {e}
  rw [Equiv.apply_symm_apply]

theorem δ_ambient {k : ℕ} (a : CoordinateForm (t+c) k (OpenRing B)) (s : Tuple c 1) :
    δ B 0 k (ambient B k a) s = pullback B (faces s) k a := by
  rw [δ_apply, Fin.sum_univ_one]
  simp [ambient]

/-- The kernel of the first Čech differential on ambient forms is precisely
the relative coordinate-form submodule used for the periods. -/
theorem mem_relative_iff_δ_ambient_eq_zero {k : ℕ} (a : CoordinateForm (t+c) k (OpenRing B)) :
    a ∈ AffineRelativeForms B k ↔ δ B 0 k (ambient B k a) = 0 := by
  rw [mem_relative_iff_facet_pullback]
  constructor
  · intro h
    funext s
    rw [δ_ambient]
    change pullback B (faces s) k a = 0
    rw [faces_one]
    exact h _ _
  · intro h j b
    have e := congrFun h (oneFacet (j,b))
    rw [δ_ambient] at e
    change pullback B (faces (oneFacet (j,b))) k a = 0 at e
    rwa [faces_oneFacet] at e

/-- The first horizontal kernel identifies with the original space of relative
forms, in every de Rham degree. -/
def relativeToZero (k : ℕ) : AffineRelativeForms B k →ₗ[K] Cochain B 0 k :=
  (ambient B k).comp (AffineRelativeForms B k).subtype

theorem range_relativeToZero (k : ℕ) :
    LinearMap.range (relativeToZero B k) = LinearMap.ker (δ B 0 k) := by
  ext a
  constructor
  · rintro ⟨v, rfl⟩
    exact (mem_relative_iff_δ_ambient_eq_zero B v.val).mp v.property
  · intro h
    obtain ⟨v,rfl⟩ := (ambient_bijective B k).2 a
    exact ⟨⟨v,(mem_relative_iff_δ_ambient_eq_zero B v).mpr h⟩,rfl⟩

theorem vert_relativeToZero (k : ℕ) (a : AffineRelativeForms B k) :
    vert B 0 k (relativeToZero B k a) = relativeToZero B (k+1) (affineRelativeD B k a) :=
  funext fun s => d_pullback B (faces s) a.val

/-- The vertical complex on the family of all intersections of `p` facets. -/
def column (p : ℕ) : CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of K (Cochain B p k)) (fun k => ModuleCat.ofHom (vert B p k))
    (fun k => ModuleCat.hom_ext (LinearMap.ext fun a => vert_squared B p k a))

/-- The alternating Čech map as a cochain map of de Rham complexes. -/
def columnMap (p : ℕ) : column B p ⟶ column B (p+1) :=
  CochainComplex.ofHom (fun k => ModuleCat.ofHom (δ B p k)) (fun k => by
    simp only [column, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun a => (δ_vert B p k a).symm))

/-- The augmented double complex in the category of vector spaces over the
parameter field. -/
def doubleComplex : CochainComplex (CochainComplex (ModuleCat K) ℕ) ℕ :=
  CochainComplex.of (column B) (columnMap B) (fun p => by
    apply HomologicalComplex.hom_ext
    intro k
    exact ModuleCat.hom_ext (LinearMap.ext fun a => δ_squared B p k a))

private instance : (ComplexShape.up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun (p : ℕ) => (-1 : ℤˣ) ^ p) (pow_add _)
  rel_add p q r (h : p + 1 = q) := show p+r+1 = q+r by omega
  add_rel p q r (h : p + 1 = q) := show r+p+1 = r+q by omega
  ε'_succ := by
    rintro p _ rfl
    exact (pow_succ _ p).trans (mul_neg_one _)

private instance hasTotal : HomologicalComplex₂.HasTotal (doubleComplex B) (ComplexShape.up ℕ) :=
  fun _ => inferInstance

/-- The total Čech–de Rham complex with differential `δ + (-1)^p d` on
Čech degree `p`. Its degree-`n` summands have bidegrees `p+k=n`. -/
def total : CochainComplex (ModuleCat K) ℕ :=
  HomologicalComplex₂.total (doubleComplex B) (ComplexShape.up ℕ)

/-- The original affine relative de Rham complex, with its coordinate differential. -/
def relativeComplex : CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of K (AffineRelativeForms B k))
    (fun k => ModuleCat.ofHom (affineRelativeD B k))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext (affineRelativeD_squared B)))

private def toTotal (k : ℕ) : (relativeComplex B).X k ⟶ (total B).X k :=
  ModuleCat.ofHom (relativeToZero B k) ≫ HomologicalComplex₂.ιTotal (doubleComplex B)
    (ComplexShape.up ℕ) 0 k k (Nat.zero_add k)

set_option backward.isDefEq.respectTransparency false in
private theorem toTotal_comm (k : ℕ) :
    toTotal B k ≫ (total B).d k (k+1) = (relativeComplex B).d k (k+1) ≫ toTotal B (k+1) := by
  let C := doubleComplex B
  let S := ComplexShape.up ℕ
  have hδ : ModuleCat.ofHom (relativeToZero B k) ≫ (C.d 0 1).f k = 0 := by
    simp only [C, doubleComplex]
    exact ModuleCat.hom_ext (LinearMap.ext fun a => (mem_relative_iff_δ_ambient_eq_zero B a.val).mp a.prop)
  have hd : ModuleCat.ofHom (relativeToZero B k) ≫ (C.X 0).d k (k+1) =
      (relativeComplex B).d k (k+1) ≫ ModuleCat.ofHom (relativeToZero B (k+1)) := by
    simp only [C, doubleComplex, relativeComplex, column, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (vert_relativeToZero B k))
  change (ModuleCat.ofHom (relativeToZero B k) ≫ HomologicalComplex₂.ιTotal C S 0 k k _) ≫
    (HomologicalComplex₂.D₁ C S k (k+1) + HomologicalComplex₂.D₂ C S k (k+1)) = _
  rw [Category.assoc, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂, HomologicalComplex₂.d₁_eq C S (i₁' := 1) rfl k (k+1) (by change 1+k=k+1; omega),
    HomologicalComplex₂.d₂_eq C S 0 (i₂' := k+1) rfl (k+1) (Nat.zero_add _)]
  change ModuleCat.ofHom (relativeToZero B k) ≫
    ((1 : ℤˣ) • ((C.d 0 1).f k ≫ _) + (1 : ℤˣ) • ((C.X 0).d k (k+1) ≫ _)) = _
  rw [one_smul, one_smul, Preadditive.comp_add, ← Category.assoc, hδ, Limits.zero_comp, zero_add,
    ← Category.assoc, hd, Category.assoc]
  rfl

/-- A relative form gives a cochain in the ambient summand of the Čech total
complex. The face part of its differential vanishes because its restrictions
vanish; its vertical part is the given relative exterior derivative. -/
def relativeToTotal : relativeComplex B ⟶ total B :=
  CochainComplex.ofHom (toTotal B) (toTotal_comm B)

section Parameter

variable [Differential K]

/-- The Gauss–Manin lift on each affine stratum acts on the corresponding
component of a Čech cochain. -/
def cochainConnection (p k : ℕ) : PeriodSubquotient.Connection K (Cochain B p k) where
  deriv :=
    { toFun a s := (connection B (faces s) k).deriv (a s)
      map_zero' := funext fun s => (connection B (faces s) k).deriv.map_zero
      map_add' a b := funext fun s => (connection B (faces s) k).deriv.map_add (a s) (b s) }
  leibniz z a := funext fun s => (connection B (faces s) k).leibniz z (a s)

/-- The identification of relative forms with the horizontal kernel also
preserves the parameter connection. -/
theorem relativeToZero_horizontal (k : ℕ) : (relativeDegreeConnection B k).Horizontal
    (cochainConnection B 0 k) (relativeToZero B k) := by
  intro a
  rfl

/-- Alternating face restriction respects the parameter connection. -/
theorem δ_horizontal (p k : ℕ) : (cochainConnection B p k).Horizontal
    (cochainConnection B (p+1) k) (δ B p k) := by
  intro a
  funext s
  change δ B p k _ s = (connection B (faces s) k).deriv (δ B p k a s)
  rw [δ_apply, δ_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg _ (restrict_horizontal B (omit_subset s i) k _)

/-- Exterior differentiation respects the same parameter connection. -/
theorem vert_horizontal (p k : ℕ) : (cochainConnection B p k).Horizontal
    (cochainConnection B p (k+1)) (vert B p k) :=
  fun a => funext fun s => d_horizontal B (faces s) k (a s)

end Parameter

end
end BinomialPowerSums.FaceStratumCech
