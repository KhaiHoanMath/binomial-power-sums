import BinomialPowerSums.ComparisonPositiveEmbedding

/-! # Reduction to wedges of the chosen coordinate differentials

Expand one differential at a time by the product rule. The degree
cost is bounded by the sum of the degrees of the inputs, including
the coefficient. No rank or independence assumption on the chosen
coordinates is needed.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient RelativePeriodAlgebra GeometricObstruction.Ramified.Arithmetic
open scoped Differential Classical
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)
open QuarticJet QuarticJet.Frobenius UniversalExterior KaehlerDifferential Filter

variable {p m n k : ℕ} {s t : Finset A} {x y : A}

open Function

/-- Forms of bounded total degree in the chosen affine coordinates.
Only differentials of the coordinates themselves occur. -/
def coordinateForms (p : ℕ) (t : Finset A) (m k : ℕ) : Submodule ℤ (Rel A k) :=
  Submodule.span ℤ {x | ∃ (a : A) (v : Fin k → A), PolynomialAt p t m a ∧
    (∀ i, v i ∈ t) ∧ a • exactWedge K v = x}

private theorem update_map {A ι W : Type} [DecidableEq ι] (g : A → W) (v : ι → A) (i : ι) (a : A) :
    (fun j => g (update v i a j)) = update (fun j => g (v j)) i (g a) := by
  ext j
  by_cases hj : j = i <;> simp [hj]

private theorem expand_slot (v : Fin k → A) (i : Fin k) (M : Submodule ℤ (Rel A k))
    {b : ℕ} (h : ∀ z ∈ t, ∀ a : A, PolynomialAt p t b a →
      a • exactWedge K (update v i z) ∈ M)
    (hx : PolynomialAt p t n x) (hy : PolynomialAt p t m y) (hm : m+n ≤ b) :
    y • exactWedge K (update v i x) ∈ M := by
  induction hx generalizing y m with
  | scalar a _ =>
    have h₀ : (exteriorPower.ιMulti A k) (update (fun j => D K A (v j)) i 0) = 0 := by
      apply (exteriorPower.ιMulti A k).map_coord_zero (i := i)
      rw [Function.update_self]
    rw [exactWedge,update_map,Derivation.map_algebraMap,h₀,smul_zero]
    exact M.zero_mem
  | coordinate x hx => exact h x hx y (.raise (by omega) hy)
  | @add n a c ha hc ih jh =>
    simp only [exactWedge,update_map,map_add,AlternatingMap.map_update_add,smul_add]
    apply M.add_mem
    · simpa only [exactWedge,update_map] using ih hy hm
    · simpa only [exactWedge,update_map] using jh hy hm
  | @mul l n a c ha hc ih jh =>
    simp only [exactWedge,update_map,Derivation.leibniz,AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul,smul_add,smul_smul]
    apply M.add_mem
    · simpa only [exactWedge,update_map] using jh (hy.mul ha) (by omega)
    · simpa only [exactWedge,update_map] using ih (hy.mul hc) (by omega)
  | raise h _ ih => exact ih hy (by omega)

private theorem expand_wedge (v : Fin k → A) (I : Finset (Fin k))
    {b c : ℕ} (h : ∀ i ∈ I, PolynomialAt p t c (v i))
    (h' : ∀ i ∉ I, v i ∈ t) (hx : PolynomialAt p t m x) (hm : m + I.card*c ≤ b) :
    x • exactWedge K v ∈ coordinateForms p t b k := by
  induction I using Finset.induction_on generalizing v x m with
  | empty =>
    simp only [Finset.card_empty,zero_mul,add_zero] at hm
    exact Submodule.subset_span ⟨_,v,.raise hm hx,fun i => h' i (Finset.notMem_empty _),rfl⟩
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul] at hm
    rw [← Function.update_eq_self i v]
    refine expand_slot v i (coordinateForms p t b k) (b := m+c) ?_
      (h i (Finset.mem_insert_self ..)) hx le_rfl
    intro z hz a ha
    refine ih (update v i z) ?_ ?_ ha (by omega)
    · intro j hj
      rw [update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
      exact h j (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases hji : j = i
      · rwa [hji,update_self]
      · rw [update_of_ne hji]
        exact h' j (by simp [hji,hj])

theorem coordinateForms_le [Fact p.Prime] {c b : ℕ}
    (hs : ∀ a ∈ s, PolynomialAt p t c a) (hb : c*m + k*c ≤ b) :
    formsAt s m k ≤ coordinateForms p t b k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,v,ha,hv,rfl⟩
  apply expand_wedge v Finset.univ (fun i _ => hs _ (hv i))
    (fun i h => (h (Finset.mem_univ i)).elim) (PolynomialAt.of_weight hs ha)
  simpa using hb

end
end BinomialPowerSums.AffineComparison
