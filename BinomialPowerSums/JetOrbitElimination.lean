import BinomialPowerSums.JetOrbitCoordinates

/-!
# Eliminating independent linear constraints

Suppose j independent affine equations over a field cut out a fibre in
dimension n. If k of the coordinates at a point of that fibre are
algebraically independent, then j + k ≤ n. Equality makes every
coordinate a polynomial in the selected coordinates on the whole fibre.
-/

namespace BinomialPowerSums.JetOrbit

open Module MvPolynomial
noncomputable section
set_option maxHeartbeats 600000

variable {R E : Type} [Field R] [Field E] [Algebra R E] {k j n : ℕ}

theorem no_affine_relation {x : Fin k → E} (hx : AlgebraicIndependent R x)
    (c : R) (u : Fin k → R) (he : algebraMap R E c + (∑ i, u i • x i) = 0) :
    ∀ i, u i = 0 := by
  have h := algebraicIndependent_iff.mp hx (C c + ∑ i, C (u i) * X i) (by
    simpa only [map_add,map_sum,map_mul,aeval_C,aeval_X,Algebra.smul_def] using
      (show algebraMap R E c + (∑ i, algebraMap R E (u i) * x i) = 0 from
        by simpa only [Algebra.smul_def] using he))
  have hz : c = 0 := by simpa using congrArg (aeval (fun _ : Fin k => (0:R))) h
  rw [hz,map_zero,zero_add] at he
  exact Fintype.linearIndependent_iff.mp hx.linearIndependent u he

variable (a : Fin j → Fin n → R) (b : Fin j → R)
  (p : Fin k → Fin n)

/-- The rows of the constraints followed by the selected coordinates. -/
def augmentedRows : (Fin j ⊕ Fin k) → Fin n → R :=
  Sum.elim a (fun i => Pi.single (p i) 1)

def Fibre (z : Fin n → E) : Prop :=
  ∀ i, (∑ l, algebraMap R E (a i l) * z l) = algebraMap R E (b i)

theorem linear_value (z : Fin n → E) (hz : Fibre a b z)
    (u : Fin j ⊕ Fin k → R) :
    Fintype.linearCombination R z (∑ i, u i • augmentedRows a p i) =
      algebraMap R E (∑ i, u (.inl i) * b i) + ∑ i, u (.inr i) • z (p i) := by
  have hl (i : Fin j) :
      Fintype.linearCombination R z (augmentedRows a p (.inl i)) = algebraMap R E (b i) := by
    simp only [Fintype.linearCombination_apply,Algebra.smul_def,augmentedRows,Sum.elim_inl,hz i]
  have hr (i : Fin k) : Fintype.linearCombination R z (augmentedRows a p (.inr i)) = z (p i) := by
    simp [Fintype.linearCombination_apply,augmentedRows,Pi.single_apply,ite_smul]
  simp only [map_sum,map_smul]
  rw [Fintype.sum_sum_type]
  simp only [hl,hr,map_mul,Algebra.smul_def]

theorem independent_rows (ha : LinearIndependent R a)
    {z : Fin n → E} (hz : Fibre a b z) (hi : AlgebraicIndependent R (z ∘ p)) :
    LinearIndependent R (augmentedRows a p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  have ht := linear_value a b p z hz u
  rw [hu,map_zero] at ht
  have he := no_affine_relation hi _ (fun i => u (.inr i)) ht.symm
  rw [Fintype.sum_sum_type] at hu
  simp only [he,zero_smul,Finset.sum_const_zero,add_zero,augmentedRows,Sum.elim_inl] at hu
  exact Sum.rec (Fintype.linearIndependent_iff.mp ha (fun i => u (.inl i)) hu) he

theorem dimension (ha : LinearIndependent R a)
    {z : Fin n → E} (hz : Fibre a b z) (hi : AlgebraicIndependent R (z ∘ p)) :
    j + k ≤ n := by
  simpa using (independent_rows a b p ha hz hi).fintype_card_le_finrank

theorem parametrization (ha : LinearIndependent R a)
    {z : Fin n → E} (hz : Fibre a b z) (hi : AlgebraicIndependent R (z ∘ p))
    (hd : j+k = n) :
    ∃ q : Fin n → MvPolynomial (Fin k) R, ∀ y : Fin n → E, Fibre a b y →
      ∀ i, aeval (y ∘ p) (q i) = y i := by
  have ht : Function.Surjective (Fintype.linearCombination R (augmentedRows a p)) := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd])).mp
      (independent_rows a b p ha hz hi).fintypeLinearCombination_injective
  choose u hu using fun i : Fin n => ht (Pi.single i 1)
  refine ⟨fun i => C (∑ l, u i (.inl l) * b l) + ∑ l, C (u i (.inr l)) * X l,?_⟩
  intro y hy i
  have he := linear_value a b p y hy (u i)
  have hm := hu i
  rw [Fintype.linearCombination_apply] at hm
  rw [hm] at he
  have hval : Fintype.linearCombination R y (Pi.single i 1) = y i := by
    simp [Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  rw [hval] at he
  simpa only [map_add,map_sum,map_mul,aeval_C,aeval_X,Function.comp_apply,Algebra.smul_def]
    using he.symm

theorem transfer (ha : LinearIndependent R a)
    {z : Fin n → E} (hz : Fibre a b z) (hi : AlgebraicIndependent R (z ∘ p))
    (hd : j+k = n) (P : MvPolynomial (Fin n) R) (c : R)
    (he : aeval z P = algebraMap R E c) (y : Fin n → E) (hy : Fibre a b y) :
    aeval y P = algebraMap R E c := by
  obtain ⟨q,hq⟩ := parametrization a b p ha hz hi hd
  have hm (w : Fin n → E) (hw : Fibre a b w) :
      aeval (w ∘ p) (aeval q P) = aeval w P := by
    rw [MvPolynomial.comp_aeval_apply,show (fun i => aeval (w ∘ p) (q i)) = w from
      funext (hq w hw)]
  have hc : aeval q P = C c := by
    apply hi
    rw [hm z hz,he,aeval_C]
  rw [← hm y hy,hc,aeval_C]

end
end BinomialPowerSums.JetOrbit
