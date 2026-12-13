import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! # The commutator of the connecting morphism with a scalar

Consider an exact sequence A → B → C of complexes. Suppose multiplications
on A and C lift to a graded endomorphism of B. Its commutator with d
factors through a morphism C → A[1]. The commutator of the connecting
morphism with multiplication is exactly this morphism in the derived
category. This is the Leibniz identity needed for the Katz–Oda connection.
-/

namespace BinomialPowerSums.DerivedBoundary
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.mappingCone
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C]
variable (S : ShortComplex (CochainComplex C ℤ))

private abbrev cone := mappingCone S.f
private abbrev π := descShortComplex S
private abbrev δ : mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧ := (triangle S.f).mor₃
private abbrev σ (i : ℤ) := (snd S.f).v i i (add_zero i)
private abbrev τ (i : ℤ) := (mappingCone.fst S.f).1.v i (i+1) rfl

private theorem delta_f (i : ℤ) : (δ S).f i = -(τ S i) := by
  apply ext_from S.f (i+1) i rfl
  · rw [inl_v_triangle_mor₃_f, comp_neg, inl_v_fst_v]
    rfl
  · rw [inr_f_triangle_mor₃_f, comp_neg, inr_f_fst_v, neg_zero]

private theorem sigma_g (i : ℤ) : σ S i ≫ S.g.f i = (π S).f i := by
  apply ext_from S.f (i+1) i rfl
  · rw [inl_v_snd_v_assoc, zero_comp, inl_v_descShortComplex_f]
  · rw [inr_f_snd_v_assoc, inr_f_descShortComplex_f]

/-- A graded lift together with the factorization of its defect. The
right shift is absorbed in the type of the correction morphism. -/
structure GradedLift (u : S.X₁ ⟶ S.X₁) (v : S.X₃ ⟶ S.X₃)
    (a : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧) where
  m : ∀ i, S.X₂.X i ⟶ S.X₂.X i
  left : ∀ i, S.f.f i ≫ m i = u.f i ≫ S.f.f i
  right : ∀ i, m i ≫ S.g.f i = S.g.f i ≫ v.f i
  defect : ∀ i, m i ≫ S.X₂.d i (i+1) = S.X₂.d i (i+1) ≫ m (i+1) +
    S.g.f i ≫ a.f i ≫ S.f.f (i+1)

variable {S} {u : S.X₁ ⟶ S.X₁} {v : S.X₃ ⟶ S.X₃} {a : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧}
private abbrev entry (a : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧) (i : ℤ) : S.X₃.X i ⟶ S.X₁.X (i+1) := a.f i

namespace GradedLift
variable (L : GradedLift S u v a)

private def M (i : ℤ) : (cone S).X i ⟶ (cone S).X i :=
  (τ S i ≫ u.f (i+1) - (π S).f i ≫ entry a i) ≫ (inl S.f).v (i+1) i (by omega) +
  σ S i ≫ L.m i ≫ (inr S.f).f i

private theorem M_fst (i : ℤ) :
    L.M i ≫ τ S i = τ S i ≫ u.f (i+1) - (π S).f i ≫ entry a i := by
  simp only [M, τ, add_comp, Category.assoc, inl_v_fst_v, Category.comp_id,
    inr_f_fst_v, comp_zero, add_zero]

private theorem M_snd (i : ℤ) : L.M i ≫ σ S i = σ S i ≫ L.m i := by
  simp only [M, σ, add_comp, Category.assoc, inl_v_snd_v, comp_zero, zero_add,
    inr_f_snd_v, Category.comp_id]

private theorem M_delta (i : ℤ) :
    L.M i ≫ (δ S).f i = (δ S).f i ≫ (u⟦(1 : ℤ)⟧').f i + (π S).f i ≫ a.f i := by
  rw [delta_f, comp_neg, M_fst, neg_comp, neg_sub, sub_eq_add_neg, add_comm]
  rfl

private theorem M_pi (i : ℤ) : L.M i ≫ (π S).f i = (π S).f i ≫ v.f i := by
  rw [← sigma_g, ← Category.assoc, M_snd, Category.assoc, L.right, Category.assoc]

private theorem M_comm (i : ℤ) :
    L.M i ≫ (cone S).d i (i+1) = (cone S).d i (i+1) ≫ L.M (i+1) := by
  apply ext_to S.f (i+1) (i+1+1) rfl
  · apply neg_injective
    rw [← comp_neg, ← comp_neg, ← delta_f]
    rw [Category.assoc, ← (δ S).comm, ← Category.assoc, M_delta, add_comp,
      Category.assoc, (u⟦(1 : ℤ)⟧').comm, ← Category.assoc, (δ S).comm,
      Category.assoc ((π S).f i), a.comm, ← Category.assoc ((π S).f i), (π S).comm,
      Category.assoc _ (L.M _), M_delta, comp_add, Category.assoc, Category.assoc]
  · rw [Category.assoc, d_snd_v _ i _ rfl, comp_add, ← Category.assoc, M_fst,
      ← Category.assoc (L.M _), M_snd, Category.assoc (σ S i), L.defect,
      comp_add, ← Category.assoc (σ S i) (S.g.f _), sigma_g,
      Category.assoc _ (L.M _), M_snd, ← Category.assoc ((cone S).d _ _), d_snd_v _ i _ rfl,
      add_comp, sub_comp]
    simp only [Category.assoc, τ, σ, entry, L.left]
    abel

private def onCone : cone S ⟶ cone S where
  f := L.M
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    exact L.M_comm i

private theorem onCone_pi : L.onCone ≫ π S = π S ≫ v :=
  HomologicalComplex.hom_ext _ _ L.M_pi

private theorem onCone_delta :
    L.onCone ≫ δ S = δ S ≫ (u⟦(1 : ℤ)⟧') + π S ≫ a :=
  HomologicalComplex.hom_ext _ _ L.M_delta

open DerivedCategory
variable [HasDerivedCategory C]
include L

/-- The difference between the two orders of applying the connecting map
and the endomorphism is exactly the correction term of the graded lift. -/
theorem commutator (hS : S.ShortExact) :
    Q.map v ≫ triangleOfSESδ hS =
      triangleOfSESδ hS ≫ (Q.map u)⟦(1 : ℤ)⟧' +
        (show Q.obj S.X₃ ⟶ (Q.obj S.X₁)⟦(1 : ℤ)⟧ from Q.map a ≫ (Q.commShiftIso (1 : ℤ)).hom.app S.X₁) := by
  have := quasiIso_descShortComplex hS
  apply (cancel_epi (Q.map (π S))).mp
  rw [← Category.assoc, ← Functor.map_comp, ← L.onCone_pi, Functor.map_comp,
    Category.assoc, comp_add, ← Category.assoc _ (Q.map a), ← Functor.map_comp,
    descShortComplex_triangleOfSESδ, descShortComplex_triangleOfSESδ_assoc,
    ← Category.assoc, ← Functor.map_comp, L.onCone_delta, Functor.map_add, add_comp,
    Functor.map_comp, Category.assoc]
  apply congrArg (· + _)
  exact congrArg (Q.map (δ S) ≫ ·) ((Q.commShiftIso (1 : ℤ)).hom.naturality u)

end GradedLift
end
end BinomialPowerSums.DerivedBoundary
