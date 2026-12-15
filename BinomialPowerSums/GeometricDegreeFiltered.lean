import BinomialPowerSums.GeometricDegreeCartan

/-! # Nilpotence by filtration on the Čech degree

The hypotheses describe a filtered total complex in characteristic p.
On each associated graded piece the differential is the differential
of forms and the connection acts by a local Lie derivative. The local
contractions need not glue. At each stage one can lift the contracted
form separately, subtract a coboundary and raise the filtration.

The argument uses neither a degeneration theorem for a spectral sequence
nor a dimension bound on the complex.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

variable {C : Type} [AddCommGroup C] {p j : ℕ}

/-- A filtered cochain complex with distinguished degree j. Only the
operators on the total additive group and the subgroup in that degree
are needed. The filtration is decreasing in Čech degree. -/
structure Filtered (p j : ℕ) (C : Type) [AddCommGroup C] where
  d : C →+ C
  T : C →+ C
  degree : AddSubgroup C
  F : ℕ → AddSubgroup C
  square_zero : ∀ x, d (d x) = 0
  commute : Function.Commute T d
  degree_T : ∀ x ∈ degree, T x ∈ degree
  first : F 0 = ⊤
  last : ∀ x ∈ degree, x ∈ F (j+1) → x = 0
  d_mem : ∀ k, ∀ x ∈ F k, d x ∈ F k
  T_mem : ∀ k, ∀ x ∈ F k, T x ∈ F k
  local_forms : ∀ k ≤ j, ∃ (A : Type) (_ : Ring A) (G : Calculus p A) (proj : C →+ A),
    (∀ x ∈ F k, proj (T x) = G.lie (proj x)) ∧
    (∀ x ∈ F k, proj (d x) = G.d (proj x)) ∧
    (∀ x ∈ F k, proj x = 0 → x ∈ F (k+1)) ∧
    (∀ x ∈ F k, x ∈ degree → ∃ y ∈ F k, d y ∈ degree ∧ proj y = G.contraction (proj x))

/-- The negative of Euler curvature on the complex. -/
def curvature (T : C →+ C) (p : ℕ) : C →+ C where
  toFun x := T x - T^[p] x
  map_zero' := by
    have hz : T^[p] 0 = 0 := by
      induction p with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
    rw [map_zero,hz,sub_zero]
  map_add' x y := by
    have ha : T^[p] (x+y) = T^[p] x + T^[p] y := by
      induction p with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
    rw [ha,map_add,add_sub_add_comm]

theorem curvature_apply (T : C →+ C) (p : ℕ) (x : C) :
    curvature T p x = T x - T^[p] x := rfl

namespace Filtered

variable (K : Filtered p j C)

theorem curvature_commute : Function.Commute (curvature K.T p) K.d := by
  intro x
  rw [curvature_apply,curvature_apply,K.commute x,K.commute.iterate_left p x,map_sub]

private theorem iterate_mem (S : AddSubgroup C) (h : ∀ x ∈ S, K.T x ∈ S)
    (n : ℕ) {x : C} (hx : x ∈ S) : K.T^[n] x ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

/-- A closed cochain is carried one step deeper modulo exact cochains. -/
theorem raise (hp : p.Prime) {k : ℕ} (hk : k ≤ j) {x : C} (hx : x ∈ K.degree)
    (hf : x ∈ K.F k) (hd : K.d x = 0) :
    ∃ z ∈ K.degree, z ∈ K.F (k+1) ∧ K.d z = 0 ∧ ∃ y, curvature K.T p x = z + K.d y := by
  obtain ⟨A,_,G,π,hT,hdπ,hker,hlift⟩ := K.local_forms k hk
  obtain ⟨y,hy,hdy,hyπ⟩ := hlift x hf hx
  have hiter (n : ℕ) : π (K.T^[n] x) = G.lie^[n] (π x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',hT _ (K.iterate_mem _ (K.T_mem k) n hf),
        ih,Function.iterate_succ_apply']
  refine ⟨curvature K.T p x - K.d y,?_,?_,?_,y,(sub_add_cancel _ _).symm⟩
  · exact K.degree.sub_mem (K.degree.sub_mem (K.degree_T x hx)
      (K.iterate_mem _ K.degree_T p hx)) hdy
  · apply hker
    · exact (K.F k).sub_mem ((K.F k).sub_mem (K.T_mem k _ hf)
        (K.iterate_mem _ (K.T_mem k) p hf)) (K.d_mem k y hy)
    · have hz : G.d (π x) = 0 := by rw [← hdπ x hf,hd,map_zero]
      rw [curvature_apply,map_sub,map_sub,hT _ hf,hiter,hdπ _ hy,hyπ,G.cartan hp,
        hz,map_zero,add_zero,sub_self]
  · rw [map_sub,K.square_zero,← K.curvature_commute x,hd,map_zero,sub_zero]

/-- The (j+1)st curvature power vanishes on degree-j cohomology. -/
theorem curvature_exact (hp : p.Prime) {x : C} (hx : x ∈ K.degree) (hd : K.d x = 0) :
    ∃ y, (curvature K.T p)^[j+1] x = K.d y := by
  have h (k : ℕ) (hk : k ≤ j+1) :
      ∃ z ∈ K.degree, z ∈ K.F k ∧ K.d z = 0 ∧ ∃ y, (curvature K.T p)^[k] x = z + K.d y := by
    induction k with
    | zero => exact ⟨x,hx,by rw [K.first]; exact AddSubgroup.mem_top _,hd,0,by simp⟩
    | succ k ih =>
      obtain ⟨z,hz,hf,hdz,y,hy⟩ := ih (by omega)
      obtain ⟨u,hu,hfu,hdu,w,hw⟩ := K.raise hp (by omega) hz hf hdz
      refine ⟨u,hu,hfu,hdu,w + curvature K.T p y,?_⟩
      rw [Function.iterate_succ_apply',hy,map_add,K.curvature_commute y,hw,add_assoc,map_add]
  obtain ⟨z,hz,hf,_,y,hy⟩ := h (j+1) le_rfl
  exact ⟨y,by rw [hy,K.last z hz hf,zero_add]⟩

end Filtered

/-- A map into closed cochains that respects a connection modulo boundaries
also respects every iterate modulo boundaries. -/
theorem iterate_mod_boundary {M : Type} (f : M → C) (U : M → M) (T d : C →+ C)
    (hcomm : Function.Commute T d) (h : ∀ x, ∃ y, f (U x) = T (f x) + d y)
    (n : ℕ) (x : M) : ∃ y, f (U^[n] x) = T^[n] (f x) + d y := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := h (U^[n] x)
    refine ⟨T y + z,?_⟩
    rw [Function.iterate_succ_apply',hz,hy,map_add,hcomm y,
      Function.iterate_succ_apply',add_assoc,map_add]

/-- An integral additive group with an operator reducing to the action on
cohomology. Injectivity of reduction modulo p only enters through detection
of coboundaries. -/
structure Reduction {M : Type} [AddCommGroup M] (U : M →+ M) (K : Filtered p j C) where
  lift : M →+ C
  degree : ∀ x, lift x ∈ K.degree
  closed : ∀ x, K.d (lift x) = 0
  horizontal : ∀ x, ∃ y, lift (U x) = K.T (lift x) + K.d y
  detect : ∀ x, (∃ y, lift x = K.d y) → ∃ z, x = p • z

/-- Transfer to an actual divisibility statement on the integral group. -/
theorem Reduction.divisible {M : Type} [AddCommGroup M] {U : M →+ M} {K : Filtered p j C}
    (R : Reduction U K) (hp : p.Prime) (x : M) : ∃ z, (curvature U p)^[j+1] x = p • z := by
  have h (u) : ∃ y, R.lift (curvature U p u) = curvature K.T p (R.lift u) + K.d y := by
    obtain ⟨y,hy⟩ := R.horizontal u
    obtain ⟨z,hz⟩ := iterate_mod_boundary _ _ _ _ K.commute R.horizontal p u
    exact ⟨y-z,by rw [curvature_apply,curvature_apply,map_sub,hy,hz,add_sub_add_comm,map_sub]⟩
  apply R.detect
  obtain ⟨y,hy⟩ := K.curvature_exact hp (R.degree x) (R.closed x)
  obtain ⟨z,hz⟩ := iterate_mod_boundary _ _ _ _ K.curvature_commute h (j+1) x
  exact ⟨y+z,by rw [hz,hy,map_add]⟩

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
