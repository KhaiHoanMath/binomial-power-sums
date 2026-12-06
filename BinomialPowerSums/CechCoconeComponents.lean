import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

/-! # Coordinates and signs in the two-column cochain complex

In the projections from the mapping cocone of g, the differential on the
overlap coordinate is minus g on the first coordinate minus the ordinary
differential on the second. For the Čech morphism g = left − right, the
first contribution is right − left.
-/

namespace BinomialPowerSums.CechCoconeComponents
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B : CochainComplex C ℤ} (g : A ⟶ B)
set_option backward.isDefEq.respectTransparency false

/-- The two coordinates in each degree, with exactly the projections and
inclusions used in the differential formula. -/
def coordinateIso (n : ℤ) : (mappingCocone g).X n ≅ A.X n ⊞ B.X (n-1) where
  hom := biprod.lift ((mappingCocone.fst g).f n) ((mappingCocone.snd g).v n (n-1) (by omega))
  inv := biprod.desc ((mappingCocone.inl g).v n n (by omega)) ((mappingCocone.inr g).1.v (n-1) n (by omega))
  hom_inv_id := by rw [biprod.lift_desc]; exact mappingCocone.id_X _ _ _ _
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
        biprod.lift_snd, Category.comp_id, Category.id_comp, biprod.inl_fst, biprod.inr_snd,
        biprod.inr_fst, biprod.inl_snd, mappingCocone.inl_v_fst_f, mappingCocone.inl_v_snd_v,
        mappingCocone.inr_v_fst_f, mappingCocone.inr_v_snd_v]

/-- The overlap projection has coboundary minus the restriction of
the first projection. -/
theorem δ_snd : δ (-1) 0 (mappingCocone.snd g) = -Cochain.ofHom (mappingCocone.fst g ≫ g) := by
  unfold mappingCocone.snd mappingCocone.fst
  rw [Cochain.δ_leftShift _ (-1) (-1) 0 (zero_add _) 1 (by decide)]
  simp [mappingCone.δ_snd, Cochain.ofHom_comp]

/-- Differential of the overlap coordinate of a degree-n Čech cochain. -/
theorem d_snd (n : ℤ) :
    (mappingCocone g).d n (n+1) ≫ (mappingCocone.snd g).v (n+1) n (by omega) =
      -((mappingCocone.fst g).f n ≫ g.f n) -
        (mappingCocone.snd g).v n (n-1) (by omega) ≫ B.d (n-1) n := by
  have h := congrArg (fun z : Cochain (mappingCocone g) B 0 ↦ z.v n n (add_zero n)) (δ_snd g)
  rw [δ_v (-1) 0 (by decide) _ _ _ _ (n-1) (n+1) rfl rfl] at h
  simpa only [Int.negOnePow_zero, one_smul, Cochain.neg_v, Cochain.ofHom_v,
    HomologicalComplex.comp_f, sub_eq_add_neg] using (eq_sub_of_add_eq' h)

end
end BinomialPowerSums.CechCoconeComponents
