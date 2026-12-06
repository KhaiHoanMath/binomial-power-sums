import BinomialPowerSums.ConnectingCommutator

/-! # The cone lift for an additive operator with a prescribed scalar defect
For a short exact sequence, an operator on the middle graded object need
not commute with its differential. When the commutator factors through
the quotient followed by the kernel, it determines the commutator on the
connecting morphism. The proof uses the two summands of the mapping cone. -/

namespace BinomialPowerSums.ConnectingCommutator
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CochainComplex
open CategoryTheory.Category
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe w
variable {C : Type*} [Category* C] [Abelian C] {S : ShortComplex (CochainComplex C ℤ)}
private abbrev l (n : ℤ) := (mappingCone.inl S.f).v (n+1) n (by lia)
private abbrev r (n : ℤ) := (mappingCone.inr S.f).f n

/-- Graded data measuring the defect of an operator with respect to a
short exact sequence. Here m is not required to be a cochain map. -/
structure ScalarData (S : ShortComplex (CochainComplex C ℤ)) where
  a : S.X₁ ⟶ S.X₁
  b : S.X₃ ⟶ S.X₃
  t : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧
  m (n : ℤ) : S.X₂.X n ⟶ S.X₂.X n
  left (n : ℤ) : S.f.f n ≫ m n = a.f n ≫ S.f.f n
  right (n : ℤ) : m n ≫ S.g.f n = S.g.f n ≫ b.f n
  defect (n : ℤ) : m n ≫ S.X₂.d n (n+1) =
    S.X₂.d n (n+1) ≫ m (n+1) + S.g.f n ≫ t.f n ≫ S.f.f (n+1)

namespace ScalarData
variable (M : ScalarData S)
private def level (n : ℤ) : (mappingCone S.f).X n ⟶ (mappingCone S.f).X n :=
  (mappingCone.fst S.f).1.v n (n+1) rfl ≫ M.a.f (n+1) ≫ l n +
  (mappingCone.snd S.f).v n n (add_zero n) ≫ (M.m n ≫ r n - S.g.f n ≫ M.t.f n ≫ l n)

@[reassoc] private theorem l_level (n : ℤ) :
    l n ≫ M.level n = M.a.f (n+1) ≫ l n := by
  simp [level,l]

@[reassoc] private theorem r_level (n : ℤ) :
    r n ≫ M.level n = M.m n ≫ r n - S.g.f n ≫ M.t.f n ≫ l n := by
  simp [level,r]

@[reassoc] private theorem l_d (n : ℤ) :
    l n ≫ (mappingCone S.f).d n (n+1) =
      S.f.f (n+1) ≫ r (n+1) - S.X₁.d (n+1) (n+1+1) ≫ l (n+1) :=
  mappingCone.inl_v_d S.f _ _ _ (by lia) (by lia)

@[reassoc] private theorem r_d (n : ℤ) :
    r n ≫ (mappingCone S.f).d n (n+1) = S.X₂.d n (n+1) ≫ r (n+1) :=
  mappingCone.inr_f_d S.f _ _

private theorem t_d (n : ℤ) :
    M.t.f n ≫ S.X₁.d (n+1) (n+1+1) = -(S.X₃.d n (n+1) ≫ M.t.f (n+1)) := by
  have ht := M.t.comm n (n+1)
  rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul,
    comp_neg] at ht
  exact neg_eq_iff_eq_neg.mp ht

private theorem d_level (n : ℤ) :
    M.level n ≫ (mappingCone S.f).d n (n+1) = (mappingCone S.f).d n (n+1) ≫ M.level (n+1) := by
  apply mappingCone.ext_from S.f (n+1) n rfl
  · change l n ≫ _ = l n ≫ _
    rw [l_level_assoc, l_d, l_d_assoc, sub_comp, assoc, assoc, r_level, l_level]
    have hz : S.f.f (n+1) ≫ S.g.f (n+1) = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply] using
        congrArg (fun f => f.f (n+1)) S.zero
    simp only [comp_sub, assoc, reassoc_of% hz, zero_comp, sub_zero,
      reassoc_of% (M.left (n+1)), M.a.comm_assoc]
  · change r n ≫ _ = r n ≫ _
    rw [r_level_assoc, r_d_assoc, sub_comp, assoc, r_d, assoc, assoc, l_d, r_level]
    simp only [comp_sub, sub_sub, assoc, ← M.t_d, M.defect, add_comp,
      S.g.comm_assoc]
    abel

/-- The honest chain endomorphism of the mapping cone. -/
def coneLift : mappingCone S.f ⟶ mappingCone S.f where
  f := M.level
  comm' i j h := by
    change i+1 = j at h
    subst j
    exact M.d_level i

/-- The cone operator projects to b on the quotient. -/
theorem coneLift_desc : M.coneLift ≫ mappingCone.descShortComplex S =
    mappingCone.descShortComplex S ≫ M.b := by
  ext n
  apply mappingCone.ext_from S.f (n+1) n rfl
  · change l n ≫ M.level n ≫ _ = l n ≫ _ ≫ _
    rw [l_level_assoc]
    simp [l]
  · change r n ≫ M.level n ≫ _ = r n ≫ _ ≫ _
    rw [r_level_assoc, sub_comp, assoc, assoc, assoc]
    simp [l,r,M.right]

/-- The correction in the top-right corner of the cone lift gives the
additional term for the boundary projection. -/
theorem coneLift_boundary : M.coneLift ≫ (mappingCone.triangle S.f).mor₃ =
    (mappingCone.triangle S.f).mor₃ ≫ M.a⟦1⟧' + mappingCone.descShortComplex S ≫ M.t := by
  ext n
  apply mappingCone.ext_from S.f (n+1) n rfl
  · change l n ≫ M.level n ≫ _ = l n ≫ (_ ≫ _ + _ ≫ _)
    rw [l_level_assoc]
    simp [l, Category.assoc]
  · change r n ≫ M.level n ≫ _ = r n ≫ (_ ≫ _ + _ ≫ _)
    rw [r_level_assoc,sub_comp,assoc,assoc,assoc]
    simp [l,r,Category.assoc]

/-- An operator on the middle graded object gives a formula for the
commutator of the derived connecting morphism with its endpoint actions. -/
theorem derived_formula [HasDerivedCategory.{w} C] (hS : S.ShortExact) :
    DerivedCategory.Q.map M.b ≫ DerivedCategory.triangleOfSESδ hS =
      DerivedCategory.triangleOfSESδ hS ≫ (DerivedCategory.Q.map M.a)⟦1⟧' +
      DerivedCategory.Q.map M.t ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁ :=
  connecting_commutator hS M.a M.b M.t M.coneLift M.coneLift_desc M.coneLift_boundary

end ScalarData
end
end BinomialPowerSums.ConnectingCommutator
