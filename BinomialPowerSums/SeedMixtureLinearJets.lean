import BinomialPowerSums.SeedMixtureGerms

/-!
# Simultaneous linear independence of full derivative blocks

For each row independently, take d consecutive derivatives, where d
is the sharp differential order of its seed. All these derivatives
together with 1 are linearly independent over ℂ(z), provided the
solution germs for each individual label are independent over ℚ.
The family may be infinite and the starting orders arbitrary.
This is a linear statement. Algebraic independence requires the
shorter blocks of Theorem 12.1.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets LucasRelations SeedPropagation.Descent
  SeedScalarTaylorContinuation
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

theorem shifted_vectors (f : Label) (k : ℕ) :
    LinearIndependent K (fun j : Fin f.order => vector f (k+j.val)) := by
  have h : SeedJetCommon.NoFactorization (constantSeries f.source) f.order := by
    cases f with
    | ordinary s => exact complex_ordinary_series (s+3) (by omega)
    | alternating s => exact complex_alternating_series (s+3) (by omega)
  have hn : ComplexSeed.jet f.source k ≠ 0 := by rw [jet_eq]; exact seed_jet_ne_zero f k
  have hi := ComplexSeed.vector_independent h _ (ComplexSeed.all_mem (least f) k) hn
  have he (n : ℕ) : (ComplexSeed.ambient.deriv^[n]) (ComplexSeed.jet f.source k) =
      ComplexSeed.jet f.source (k+n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,ComplexSeed.deriv_jet,← Nat.add_assoc k n 1]
  apply LinearIndependent.of_comp (block f).subtype
  simp_rw [he] at hi
  exact hi

variable {ι : Type*}

/-- One full derivative block for every selected row. -/
abbrev Positions (g : ι → Label) := Σ i, Fin (g i).order

def derivatives (g : ι → Label) (U : ι → ℕ → ℚ) (k : ι → ℕ) (p : Positions g) : L :=
  jet (U p.1) (k p.1 + p.2.val)

private theorem independent_sigma {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    {J : ι → Type} [∀ i,Fintype (J i)] (Z : ∀ i, J i → M i)
    (hz : ∀ i, LinearIndependent F (Z i))
    (φ : ∀ i, M i →ₗ[F] W)
    (hd : ∀ s : Finset ι, ∀ x : ∀ i, M i,
      (∑ i ∈ s, φ i (x i)) = 0 → ∀ i ∈ s, x i = 0) :
    LinearIndependent F (fun p : Σ i, J i => φ p.1 (Z p.1 p.2)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a hs
  let t := s.image Sigma.fst
  let b (p : Σ i, J i) := if p ∈ s then a p else 0
  let x (i : ι) := ∑ j : J i, b ⟨i,j⟩ • Z i j
  have h : (∑ i ∈ t, φ i (x i)) = 0 := by
    have hsum : (∑ p ∈ t.sigma (fun i => (Finset.univ : Finset (J i))),
        b p • φ p.1 (Z p.1 p.2)) = 0 := by
      refine Eq.trans ?_ hs
      symm
      calc
        _ = ∑ p ∈ s, b p • φ p.1 (Z p.1 p.2) := by
          exact Finset.sum_congr rfl fun i h => by rw [show b i = a i from if_pos h]
        _ = _ := by
          apply Finset.sum_subset
          · intro p hp
            exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
          · intro p _ hp
            rw [show b p = 0 from if_neg hp,zero_smul]
    rw [Finset.sum_sigma] at hsum
    simpa only [x,map_sum,map_smul] using hsum
  rintro ⟨i,j⟩ hp
  have hv := hd t x h i (Finset.mem_image_of_mem _ hp)
  have := Fintype.linearIndependent_iff.mp (hz i) (fun j => b ⟨i,j⟩) hv j
  simpa only [b,if_pos hp] using this

/-- The complete derivative blocks are jointly independent modulo the
rational functions. -/
theorem reduced_independent (g : ι → Label) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (g i).solutions) (hi : IndependentGerms g U)
    (k : ι → ℕ) :
    LinearIndependent K (ground.mkQ ∘ derivatives g U k) := by
  let Z (i : ι) (j : Fin (g i).order) : block (g i) := vector (g i) (k i+j.val)
  let φ (i : ι) : block (g i) →ₗ[K] (L ⧸ ground) := evaluate ground (g i) (U i)
  have hZ : ∀ i, LinearIndependent K (Z i) := fun i => shifted_vectors (g i) (k i)
  have he := @independent_sigma ι (RatFunc ℂ) (L ⧸ ground)
    inferInstance inferInstance inferInstance (fun i => ↥(block (g i)))
    (fun i => inferInstanceAs (AddCommGroup (block (g i))))
    (fun i => inferInstanceAs (Module K (block (g i)))) (fun i => Fin (g i).order)
    (fun i => inferInstanceAs (Fintype (Fin (g i).order)))
    Z hZ φ (independent_evaluations g U hu hi)
  have heq : ground.mkQ ∘ derivatives g U k =
      (fun p : Positions g => φ p.1 (Z p.1 p.2)) := by
    funext p
    exact (evaluate_all ground ground_stable ground_one _ _ (hu p.1) (k p.1+p.2.val)).symm
  rw [heq]
  exact he

/-- Adjoin the constant 1 to every derivative block simultaneously. -/
theorem independent_with_one (g : ι → Label) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (g i).solutions) (hi : IndependentGerms g U)
    (k : ι → ℕ) :
    LinearIndependent K (fun p : Option (Positions g) => p.elim 1 (derivatives g U k)) := by
  have h := reduced_independent g U hu hi k
  refine linearIndependent_option.mpr ⟨LinearIndependent.of_comp ground.mkQ h,?_⟩
  intro hm
  have hd := Submodule.range_ker_disjoint h
  rw [Submodule.ker_mkQ] at hd
  exact one_ne_zero (show (1 : L) = 0 from Submodule.disjoint_def.mp hd 1 hm ground_one)

theorem independent (g : ι → Label) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (g i).solutions) (hi : IndependentGerms g U)
    (k : ι → ℕ) :
    LinearIndependent K (derivatives g U k) :=
  LinearIndependent.of_comp ground.mkQ (reduced_independent g U hu hi k)

end
end BinomialPowerSums.SeedMixture
