import BinomialPowerSums.CompanionJetsCriterion

/-!
# Initial jets under rational changes of sequence germs

Spanning of rational sequence germs transfers to every bounded family of
formal derivatives. Finite changes to representatives contribute only
rational functions and their derivatives. No change-of-basis matrix is
needed in the statement.
-/

namespace BinomialPowerSums.CompanionJets

open Set Filter
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- Differentiation of a generated algebra is controlled by its
generators and the differential stability of the rational base. -/
theorem laurentD_mem_adjoin {s : Set L} {A : Subalgebra K L}
    (hle : Algebra.adjoin K s ≤ A)
    (hs : ∀ x ∈ s, laurentD x ∈ A) {x : L}
    (hx : x ∈ Algebra.adjoin K s) : laurentD x ∈ A := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a =>
    obtain ⟨b,hb⟩ := stable_ratfunc a
    rw [hb]
    exact A.algebraMap_mem b
  | add x y _ _ hx hy =>
    rw [Derivation.map_add]
    exact A.add_mem hx hy
  | mul x y hx hy hdx hdy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact A.add_mem (A.mul_mem (hle hx) hdy) (A.mul_mem (hle hy) hdx)

/-- Rational spanning of germs transfers to the derivative of any
specified order, using only the corresponding initial jets. -/
theorem jet_mem_of_germ_mem_span {ι : Type*} [Fintype ι]
    {u : ℕ → ℚ} {v : ι → ℕ → ℚ}
    (h : (u : SequenceGerm) ∈ Submodule.span ℚ (range fun i ↦ (v i : SequenceGerm)))
    (n : ℕ) (A : Subalgebra K L)
    (hv : ∀ i k, k ≤ n → jet (v i) k ∈ A) : jet u n ∈ A := by
  induction n generalizing A with
  | zero =>
    exact series_mem_of_germ_mem_span h A (fun i ↦ hv i 0 le_rfl)
  | succ n ih =>
    let T := Algebra.adjoin K (range fun p : ι × Fin (n+1) ↦ jet (v p.1) p.2.val)
    have hu : jet u n ∈ T := ih T (by
      intro i k hk
      exact Algebra.subset_adjoin ⟨(i,⟨k,by omega⟩),rfl⟩)
    rw [← laurentD_jet]
    apply laurentD_mem_adjoin (x := jet u n) (A := A) ?_ ?_ hu
    · apply Algebra.adjoin_le
      rintro _ ⟨⟨i,k⟩,rfl⟩
      exact hv i k.val (by omega)
    · rintro _ ⟨⟨i,k⟩,rfl⟩
      rw [laurentD_jet]
      exact hv i (k.val+1) (by omega)

/-- A finite independent rectangular jet family remains independent
under any same-sized rational spanning family of sequence germs. -/
theorem jets_independent_of_germ_span {ι : Type*} [Fintype ι]
    (u v : ι → ℕ → ℚ) (n : ℕ)
    (hi : AlgebraicIndependent K (fun p : ι × Fin n ↦ jet (u p.1) p.2.val))
    (hspan : ∀ i, (u i : SequenceGerm) ∈
      Submodule.span ℚ (range fun j ↦ (v j : SequenceGerm))) :
    AlgebraicIndependent K (fun p : ι × Fin n ↦ jet (v p.1) p.2.val) := by
  apply independent_of_mem_adjoin hi
  rintro ⟨i,k⟩
  apply jet_mem_of_germ_mem_span (hspan i) k.val
  intro j l hl
  exact Algebra.subset_adjoin ⟨(j,⟨l,hl.trans_lt k.isLt⟩),rfl⟩

end
end BinomialPowerSums.CompanionJets
