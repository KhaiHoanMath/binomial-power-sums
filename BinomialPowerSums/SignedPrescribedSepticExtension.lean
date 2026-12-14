import BinomialPowerSums.SignedPrescribedSeptic
import BinomialPowerSums.DiscreteChebyshevExtension

/-! # Seven prescribed initial exponents with arbitrary finite tails

All seven initial exponents are retained. At each additional cardinality,
one threshold works for every prescribed increasing tail, with unrestricted
gaps. The proof removes the initial block by a Schur complement.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open Finset Filter PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits OddHarmonicRank HarmonicRank DiscreteChebyshev
open scoped Topology PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The first seven actual coefficients form an invertible matrix at any
seven prescribed admissible parameters. -/
theorem septuple_coefficient_determinant (e : Fin 7 → ℕ) (he : StrictMono e)
    (hmin : 2 ≤ e 0) :
    Matrix.det (fun i j : Fin 7 ↦ -((coeff j.val (halfReduced (e i)) : ℚ) : ℝ)) ≠ 0 := by
  classical
  let r : Fin 7 → ℕ := fun i ↦ e i-2
  have hge (i : Fin 7) : 2 ≤ e i := le_trans hmin (he.monotone (Fin.zero_le i))
  have hr : StrictMono r := by
    intro i j hij
    have h := he hij
    have hi := hge i
    have hj := hge j
    dsimp [r]
    omega
  have hd := positive_of_initial_consecutive septicFunctions 0
    septic_consecutive_positive r hr (fun _ ↦ Nat.zero_le _)
  let α : Fin 7 → ℚ := ![0,-1,-30,-210,-1260,-13860,-180180]
  let β : Fin 7 → ℚ := ![-1/2,1/6,37/2,129/2,1369/2,9767/2,184721/2]
  let T : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := LinearMap.pi fun j ↦
    (-(α j : ℝ)) • LinearMap.proj j + (-(β j : ℝ)) • LinearMap.proj 0
  have hli : LinearIndependent ℝ
      (fun i : Fin 7 ↦ fun j : Fin 7 ↦ -((coeff j.val (halfReduced (e i)) : ℚ) : ℝ)) := by
    apply LinearIndependent.of_comp T
    have hfamily : (fun i : Fin 7 ↦ T
        (fun j : Fin 7 ↦ -((coeff j.val (halfReduced (e i)) : ℚ) : ℝ))) =
        (fun i ↦ fun j ↦ septicFunctions j (r i)) := by
      funext i j
      have h := congrFun (septicMap_reduced (e i) (hge i)) j
      have hmap (q : ℚ⟦X⟧) (k : Fin 7) : septicMap q k =
          (((α k)*coeff k.val q+(β k)*coeff 0 q : ℚ) : ℝ) := by
        refine Fin.lastCases ?_ (fun l ↦ ?_) k
        · simp only [septicMap,LinearMap.pi_apply,Fin.lastCases_last]
          rfl
        · simp only [septicMap,LinearMap.pi_apply,Fin.lastCases_castSucc]
          fin_cases l <;> rfl
      rw [hmap] at h
      push_cast at h
      change -(α j : ℝ)*-((coeff j.val (halfReduced (e i)) : ℚ) : ℝ)+
        -(β j : ℝ)*-((coeff 0 (halfReduced (e i)) : ℚ) : ℝ) = _
      nlinarith only [h]
    change LinearIndependent ℝ (fun i ↦ T
      (fun j : Fin 7 ↦ -((coeff j.val (halfReduced (e i)) : ℚ) : ℝ)))
    rw [hfamily]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hd.ne'
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hli))

private theorem coefficient_limit (k : ℕ) :
    Tendsto (fun s : ℕ ↦ -((coeff k (halfReduced s) : ℚ) : ℝ) /
      (peak (2*k+1) : ℝ)^s) atTop
      (𝓝 (-(OddHarmonicRank.leading k*(peak (2*k+1) : ℝ)))) := by
  have hp : (peak (2*k+1) : ℝ) ≠ 0 := by
    exact_mod_cast (peak_pos (2*k+1)).ne'
  have h := ((OddHarmonicRank.quotient_limit k).mul_const (peak (2*k+1) : ℝ)).neg
  convert h using 1
  funext s
  rw [halfReduced_eq,pow_succ]
  field_simp [hp]

/-- A fixed prescribed septuple remains independent after adjoining any
prescribed increasing finite tail above one common threshold. -/
theorem uniform_extension_of_septuple (e : Fin 7 → ℕ) (he : StrictMono e)
    (hmin : 2 ≤ e 0) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      LinearIndependent ℚ (fun z : Fin 7 ⊕ Fin n ↦ halfReduced (Sum.elim e t z)) := by
  let f : ℕ → ℕ → ℝ := fun k s ↦ -((coeff k (halfReduced s) : ℚ) : ℝ)
  let ρ : ℕ → ℝ := fun k ↦ (peak (2*k+1) : ℝ)
  let a : ℕ → ℝ := fun k ↦ -(OddHarmonicRank.leading k*ρ k)
  have hρ : StrictMono ρ := by
    intro i j hij
    change (peak (2*i+1) : ℝ) < peak (2*j+1)
    exact_mod_cast peak_strictMonoOn (by change 1 ≤ 2*i+1; omega)
      (by change 1 ≤ 2*j+1; omega) (by omega : 2*i+1 < 2*j+1)
  have hρpos (k : ℕ) : 0 < ρ k := by
    change (0 : ℝ) < peak (2*k+1)
    exact_mod_cast peak_pos (2*k+1)
  have hapos (k : ℕ) : 0 < a k :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (OddHarmonicRank.leading_neg k) (hρpos k))
  obtain ⟨N,hN⟩ := uniform_extension f ρ a hρ hρpos hapos coefficient_limit 7 n e
    (septuple_coefficient_determinant e he hmin)
  refine ⟨N,fun t ht hT ↦ ?_⟩
  let P : ℚ⟦X⟧ →ₗ[ℚ] (ℕ → ℝ) :=
    LinearMap.pi fun k ↦ -((Algebra.linearMap ℚ ℝ).comp (coeff k))
  apply LinearIndependent.of_comp P
  exact (hN t ht hT).restrict_scalars' ℚ

/-- Keep seven prescribed alternating companions while allowing any finite
number of further prescribed companions above one uniform cutoff. -/
theorem septuple_with_uniform_tail (e : Fin 7 → ℕ) (he : StrictMono e)
    (hmin : 3 ≤ e 0) (n j : ℕ) (hj : 0 < j) (hje : j < (e 0+1)/2) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      AlgebraicIndependent (field seeds)
        (fun z : Fin 7 ⊕ Fin n ↦ rationalLift (HalfBlocks.row (Sum.elim e t z) j)) := by
  obtain ⟨N,hN⟩ := uniform_extension_of_septuple e he (by omega) n
  refine ⟨max N (2*j+3),fun t ht hT ↦ ?_⟩
  have hl := hN t ht (fun i ↦ le_trans (le_max_left _ _) (hT i))
  let q : (Fin 7 ⊕ Fin n) ≃ Fin ((6+n)+1) :=
    finSumFinEquiv.trans (finCongr (by omega : 7+n=(6+n)+1))
  let E : Fin ((6+n)+1) → ℕ := fun i ↦ Sum.elim e t (q.symm i)
  have hge (z : Fin 7 ⊕ Fin n) : 2 ≤ Sum.elim e t z := by
    cases z with
    | inl i => have := he.monotone (Fin.zero_le i); dsimp; omega
    | inr i => have := hT i; dsimp; omega
  have hjE (z : Fin 7 ⊕ Fin n) : j < (Sum.elim e t z+1)/2 := by
    cases z with
    | inl i => have := he.monotone (Fin.zero_le i); dsimp; omega
    | inr i => have := hT i; dsimp; omega
  have h := companions_of_reduced_independence E (fun i ↦ hge (q.symm i)) j hj
    (fun i ↦ hjE (q.symm i)) (hl.comp q.symm q.symm.injective)
  convert h.comp q q.injective using 1
  funext z
  simp only [Function.comp_apply,E,Equiv.symm_apply_apply]

/-- The finite-tail extension in actual companion notation, retaining
all seven prescribed initial exponents. -/
theorem actual_septuple_with_uniform_tail (e : Fin 7 → ℕ) (he : StrictMono e)
    (hmin : 4 ≤ e 0) (n j : ℕ) (hj : 0 < j) (hje : j < e 0/2) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      AlgebraicIndependent (field seeds)
        (fun z : Fin 7 ⊕ Fin n ↦ series (alternatingCompanion (Sum.elim e t z) j)) := by
  have hge (i : Fin 7) : 4 ≤ e i := le_trans hmin (he.monotone (Fin.zero_le i))
  have hm : StrictMono (fun i ↦ e i-1) := by
    intro i k hik
    have h := he hik
    have hi := hge i
    have hk := hge k
    change e i-1 < e k-1
    omega
  obtain ⟨N,hN⟩ := septuple_with_uniform_tail (fun i ↦ e i-1) hm
    (by omega) n j hj (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ e 0)] using hje)
  refine ⟨N+1,fun t ht hT ↦ ?_⟩
  have htm : StrictMono (fun i ↦ t i-1) := by
    intro i k hik
    have h := ht hik
    have hi := hT i
    have hk := hT k
    change t i-1 < t k-1
    omega
  have h := hN (fun i ↦ t i-1) htm (by intro i; have := hT i; omega)
  convert h using 1
  funext z
  cases z with
  | inl i =>
    simp only [Sum.elim_inl,HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hge i; omega : 1 ≤ e i)]
  | inr i =>
    simp only [Sum.elim_inr,HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hT i; omega : 1 ≤ t i)]

end
end BinomialPowerSums.Coincident.SignedPrescribed
