import BinomialPowerSums.CompanionJetsTower

/-! # Transcendence bases from a finite succession of companions

A single input gives the relative transcendence degree contributed by
each function after the preceding functions and their derivatives.
It implies both the basis assertion and the total transcendence degree.
-/

namespace BinomialPowerSums.CompanionJets

open Set IntermediateField

noncomputable section

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
  (y : ι → ℕ → L) (ord : ι → ℕ)

def rows (t : Set ι) := {x : L | ∃ i ∈ t, ∃ k, y i k = x}

variable (K) in
def previous (i : ι) : IntermediateField K L :=
  IntermediateField.adjoin K (rows y {j | ord j < ord i})

variable (K) in
/-- Relative transcendence degrees of the successive differential extensions. -/
def Increments (s : ι → ℕ) : Prop :=
  ∀ i, Algebra.trdeg (previous K y ord i)
    (IntermediateField.adjoin (previous K y ord i) (range (y i))) = s i

variable {y ord} {s : ι → ℕ}

/-- Transcendence degrees add without assuming algebraic independence of
any particular choice of jets. -/
theorem Increments.total [Fintype ι] (h : Increments K y ord s)
    (hinj : Function.Injective ord) :
    Algebra.trdeg K (IntermediateField.adjoin K (rows y univ)) = ↑(∑ i, s i) := by
  classical
  have step (t : Finset ι) (hdown : ∀ i ∈ t, ∀ j, ord j < ord i → j ∈ t) :
      Algebra.trdeg K (IntermediateField.adjoin K (rows y (t : Set ι))) = ↑(∑ i ∈ t, s i) := by
    induction t using Finset.induction_on_max_value ord with
    | empty =>
      have hempty : rows y ((∅ : Finset ι) : Set ι) = ∅ := by ext; simp [rows]
      rw [hempty, IntermediateField.adjoin_empty, Finset.sum_empty, Nat.cast_zero]
      exact trdeg_eq_zero
    | insert i t hi hmax ih =>
      have ht (j : ι) : j ∈ t ↔ ord j < ord i := by
        constructor
        · intro hj
          exact (hmax j hj).lt_of_ne (fun he ↦ hi ((hinj he) ▸ hj))
        · intro hj
          exact (Finset.mem_insert.mp (hdown i (Finset.mem_insert_self i t) j hj)).resolve_left
            (fun e ↦ hj.ne (congrArg ord e))
      have hprev : (t : Set ι) = {j | ord j < ord i} := Set.ext ht
      have hrec := ih (fun a ha b hb ↦ (ht b).mpr (hb.trans ((ht a).mp ha)))
      have he : rows y (↑(insert i t) : Set ι) = rows y t ∪ range (y i) := by
        ext x
        simp only [rows, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
          Set.mem_union, Set.mem_range]
        constructor
        · rintro ⟨j, rfl | hj, k, hk⟩
          · exact Or.inr ⟨k, hk⟩
          · exact Or.inl ⟨j, hj, k, hk⟩
        · rintro (⟨j, hj, k, hk⟩ | ⟨k, hk⟩)
          · exact ⟨j, Or.inr hj, k, hk⟩
          · exact ⟨i, Or.inl rfl, k, hk⟩
      rw [he, ← IntermediateField.adjoin_adjoin_left, Finset.sum_insert hi, Nat.cast_add,
        add_comm (↑(s i) : Cardinal), ← hrec, hprev]
      let E := previous K y ord i
      change Algebra.trdeg K (IntermediateField.adjoin E (range (y i))) = Algebra.trdeg K E + _
      let T := IntermediateField.adjoin E (range (y i))
      let f : FaithfulSMul E T := (faithfulSMul_iff_algebraMap_injective E T).mpr
        (algebraMap E T).injective
      exact (trdeg_add_eq K E (A := T)).symm.trans
        (congrArg (Algebra.trdeg K E + ·) (h i))
  have hf := step Finset.univ (by simp)
  rw [Finset.coe_univ] at hf
  exact hf

variable (D : Derivation ℤ L L)

theorem stable_previous (hK : StableBase K D) (hy : ∀ i k, D (y i k) = y i (k+1))
    (ord : ι → ℕ) (i : ι) : StableBase (previous K y ord i) D := by
  intro a
  have hd : D a.val ∈ previous K y ord i := by
    refine deriv_adjoin_mem D hK (le_refl (previous K y ord i)) ?_ a.property
    rintro _ ⟨j, hj, k, rfl⟩
    rw [hy]
    exact IntermediateField.subset_adjoin _ _ ⟨j, hj, k+1, rfl⟩
  exact ⟨⟨_, hd⟩, rfl⟩

theorem Increments.independent [CharZero L] (h : Increments K y ord s)
    (hinj : Function.Injective ord) (hK : StableBase K D) (hy : ∀ i k, D (y i k) = y i (k+1)) :
    AlgebraicIndependent K (fun z : Σ i, Fin (s i) ↦ y z.1 z.2) :=
  joint_initial_independent D y (previous K y ord) ord hinj
    (fun _ j hj k ↦ IntermediateField.subset_adjoin _ _ ⟨j, hj, k, rfl⟩)
    (stable_previous D hK hy ord) hy h

variable (K) in
def initialTuple (y : ι → ℕ → L) (s : ι → ℕ) (z : Σ i, Fin (s i)) :
    IntermediateField.adjoin K (rows y univ) :=
  ⟨_, IntermediateField.subset_adjoin _ _ ⟨z.1, Set.mem_univ _, z.2, rfl⟩⟩

theorem Increments.basis [CharZero L] [Fintype ι] (h : Increments K y ord s)
    (hinj : Function.Injective ord) (hK : StableBase K D) (hy : ∀ i k, D (y i k) = y i (k+1)) :
    IsTranscendenceBasis K (initialTuple K y s) := by
  have hi : AlgebraicIndependent K (initialTuple K y s) :=
    AlgebraicIndependent.of_comp (IntermediateField.adjoin K (rows y univ)).val
      (h.independent D hinj hK hy)
  apply hi.isTranscendenceBasis_of_trdeg_le_of_finite
  rw [h.total hinj]
  simp [Fintype.card_sigma]

end
end BinomialPowerSums.CompanionJets
