import BinomialPowerSums.GeometricDegreeArithmetic
import BinomialPowerSums.SeedRamifiedSharp

/-! # Recovering the zero-exponent residue from p-curvature tests

In a ramified logarithmic frame with nilpotent residue, the pth power
of the Euler operator sends filtration step zero to step one for all
large p. On the associated graded piece our lifted curvature therefore
acts as the Euler operator itself. Its fixed powers have eventually
constant leading terms. Divisibility of these terms forces them to vanish.

The argument uses a frame only on the subquotient of interest. It imposes
no regularity or finiteness hypothesis on the ambient differential module.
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

open DifferentialBound SeedSharp

variable {V : Type} [AddCommGroup V] [Module QK V] {e n d s b : ℕ} {he : 0 < e}
  {F : Frame he n d V} {D : Connection QK V} {A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)}
  {P : ℕ → ℕ}

/-- Pullback and a fixed Laurent change of frame preserve divisibility
of the leading coefficient of a family in step zero. -/
theorem small_term (hp : Primes P) {u : ℕ → V} (hu : ∀ i, u i ∈ F.step 0)
    (ht : ∀ (f : V →ₗ[QK] QK) (m : ℤ),
      Small P (fun i => (baseMap (f (u i))).coeff m))
    (j : Fin d) : Small P (fun i => F.term (u i) 0 j) := by
  obtain ⟨k,hk⟩ :=
    (Set.finite_range fun i : Fin n × Fin d => (F.inverse i.1 i.2).order).bddBelow
  let a (l : Fin n) (i : ℕ) := pull he (baseMap (F.basis.repr (u i) l))
  have ha (l) (i) : Above (a l i) (k + 0) := by
    unfold a
    rw [← congrFun (F.coord_recover (u i)) l]
    intro m hm
    rw [Matrix.mulVec_apply,dotProduct,HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : k ≤ (F.inverse l j).order := hk ⟨(l,j),rfl⟩
    exact ((Above.of_order hj).mul (hu i j)) _ hm
  have hc (l) (m : ℤ) : Small P (fun i => (a l i).coeff m) := by
    by_cases h : (e : ℤ) ∣ m
    · obtain ⟨m,rfl⟩ := h
      simp only [a,pull_coeff]
      exact ht (F.basis.coord l) m
    · simp only [a,pull_coeff_off he _ _ h]
      exact Small.zero
  change Small P (fun i => (F.matrix.mulVec (fun l => a l i) j).coeff 0)
  simp only [Matrix.mulVec_apply,dotProduct,HahnSeries.coeff_sum]
  exact Small.sum hp _ fun l => Small.coeff_mul_left hp (ha l) (hc l) (F.matrix j l) 0

private theorem step_sub {k : ℤ} {u v : V} (hu : u ∈ F.step k) (hv : v ∈ F.step k) :
    u - v ∈ F.step k := by
  intro j m hm
  rw [map_sub,Pi.sub_apply,HahnSeries.coeff_sub,hu j _ hm,hv j _ hm,sub_zero]

private theorem factors_zero (D : Connection QK V) (b : ℕ) (v : V) :
    factors D (List.replicate b 0) v = (shift D 0)^[b] v := by
  induction b with
  | zero => rfl
  | succ b ih => rw [List.replicate_succ,factors_cons,ih,Function.iterate_succ_apply']

private theorem euler_mem (h : F.IsLogarithmic D A) (p : ℕ) {v : V} (hv : v ∈ F.step 0) :
    (shift D 0)^[p] v ∈ F.step 0 := by
  simpa only [Int.cast_zero,zero_div,factors_zero] using (h.repeat_shift p hv).1

theorem psi_mem (h : F.IsLogarithmic D A) (p b : ℕ) {v : V} (hv : v ∈ F.step 0) :
    (psi D p)^[b] v ∈ F.step 0 := by
  induction b with
  | zero => exact hv
  | succ b ih =>
    rw [Function.iterate_succ_apply',psi]
    exact step_sub (h.shift_mem _ ih) (euler_mem h p ih)

/-- Curvature powers and residue powers agree on the zeroth graded piece
as soon as the prime is at least the nilpotence index. -/
theorem psi_congr (h : F.IsLogarithmic D A) (hn : (PowerSeries.coeff 0 A)^s = 0)
    {p : ℕ} (hp : s ≤ p) (b : ℕ) {v : V} (hv : v ∈ F.step 0) :
    (psi D p)^[b] v - (shift D 0)^[b] v ∈ F.step 1 := by
  induction b with
  | zero =>
    intro j m _
    simp
  | succ b ih =>
    have hr : (shift D 0)^[p] ((psi D p)^[b] v) ∈ F.step 1 := by
      simpa only [Int.cast_zero,zero_div,factors_zero,zero_add] using
        h.raise (pow_eq_zero_of_le hp hn) (psi_mem h p b hv)
    have hsub (x y : V) : shift D 0 x - shift D 0 y = shift D 0 (x-y) := by
      simp only [shift,Rat.cast_zero,zero_smul,sub_zero,map_sub,smul_sub]
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',psi,sub_right_comm,hsub]
    exact step_sub (h.shift_mem 0 ih) hr

theorem euler_raise (h : F.IsLogarithmic D A) (hn : (PowerSeries.coeff 0 A)^s = 0)
    (hb : CurvatureBound D b) {v : V} (hv : v ∈ F.step 0) :
    (shift D 0)^[b] v ∈ F.step 1 := by
  obtain ⟨P,hp,ht⟩ := hb
  intro j m hm
  rcases (show m ≤ 0 by omega).eq_or_lt with rfl|hl
  · refine (small_term hp (fun i => psi_mem h (P i) b hv) (ht v) j).eq_zero hp ?_
    filter_upwards [hp.tends.eventually (eventually_ge_atTop s)] with i hi
    have hh := psi_congr h hn hi b hv j 0 zero_lt_one
    rw [map_sub,Pi.sub_apply,HahnSeries.coeff_sub,sub_eq_zero] at hh
    exact hh
  · exact euler_mem h b hv j m hl

/-- Only the zero root needs the improved multiplicity. The other
Euler factors keep their old multiplicities as they clear the negative
steps of the contracted lattice. -/
theorem CurvatureBound.residueBound (hb : CurvatureBound D b) (hf : HasFrame D s) :
    ResidueBound D b := by
  obtain ⟨e,he,_,_,F,_,h,hn⟩ := hf
  refine ⟨F.step (-((e-1 : ℕ) : ℤ)),extra e s (e-1),F.step_bounded _,F.step_absorbs _,
    fun _ ha => extra_nonintegral (by omega : e-1 < e) ha,?_⟩
  intro v hv
  apply F.parameter_step
  have hcomp (l t : List ℚ) : factors D (l ++ t) v = factors D l (factors D t v) := by
    simp [factors,List.foldr_append]
  rw [show -((e-1 : ℕ) : ℤ) + (e : ℤ) = 1 by omega,hcomp,factors_zero]
  exact euler_raise h hn hb (h.raise_to_zero hn (e-1) hv)

variable {r : ℕ}

/-- Every ambient connection containing the ordinary seed as a horizontal
subquotient has Euler p-curvature index at least r−1. -/
theorem ordinary_curvature_lower (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0) (h : CurvatureBound D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf D) :
    r-1 ≤ b := by
  obtain ⟨hf,hlow⟩ := ordinary_least_index hr hμ hR hl
  exact hlow.2 ((h.subquotient hsub).residueBound hf.1)

/-- The same obstruction for the signed seed, with no ramification
requirement on the ambient connection. -/
theorem alternating_curvature_lower (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) (h : CurvatureBound D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf D) :
    r-1 ≤ b := by
  obtain ⟨hf,hlow⟩ := alternating_least_index hr hμ hR hl
  exact hlow.2 ((h.subquotient hsub).residueBound hf.1)

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
