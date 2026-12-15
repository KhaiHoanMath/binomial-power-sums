import BinomialPowerSums.SeedRamifiedEuler
import BinomialPowerSums.FormalNilpotentMonodromy

/-! # Descent from arbitrary ramification to a rational residue bound

Contract the `t^(1-e)` lattice, where `z = t^e`. The product of the
`e` factors `(θ + j/e)^b`, for `j = e−1, …, 0`, raises its filtration
by `e` and thus takes it into its `z` multiple. All roots other than
zero are strictly between −1 and 0. No invariance of the frame under
the ramification group, and no rationality of its entries, are needed.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {e n d b : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]

/-- The nonzero roots of the descended residue polynomial, with multiplicity. -/
def extra (e b : ℕ) : ℕ → List ℚ :=
  Nat.rec [] (fun k s => s ++ List.replicate b (-((k+1 : ℕ) : ℚ)/e))

theorem extra_succ (e b k : ℕ) :
    extra e b (k+1) = extra e b k ++ List.replicate b (-((k+1 : ℕ) : ℚ)/e) := rfl

theorem extra_range {k : ℕ} (hk : k < e) {a : ℚ} (ha : a ∈ extra e b k) :
    -1 < a ∧ a < 0 := by
  induction k with
  | zero => simp [extra] at ha
  | succ k ih =>
    rw [extra_succ,List.mem_append] at ha
    rcases ha with ha|ha
    · exact ih (by omega) ha
    · obtain rfl := (List.mem_replicate.mp ha).2
      have he' : (0 : ℚ) < e := by exact_mod_cast (by omega : 0 < e)
      have hk' : ((k+1 : ℕ) : ℚ) < e := by exact_mod_cast hk
      have : (0 : ℚ) < (↑(k+1 : ℕ) : ℚ) := by positivity
      rw [lt_div_iff₀ he',div_lt_iff₀ he']
      constructor <;> linarith

theorem extra_nonintegral {k : ℕ} (hk : k < e) {a : ℚ} (ha : a ∈ extra e b k)
    (m : ℤ) : (m : ℚ) ≠ a := by
  rintro rfl
  obtain ⟨hl,hu⟩ := extra_range hk ha
  have : (-1 : ℤ) < m := by exact_mod_cast hl
  have : m < 0 := by exact_mod_cast hu
  omega

variable {F : Frame he n d V} {D : Connection QK V}
  {A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)}

private theorem factors_append (D : Connection QK V) (s t : List ℚ) (v : V) :
    factors D (s ++ t) v = factors D s (factors D t v) := by
  simp [factors,List.foldr_append]

theorem Frame.IsLogarithmic.raise_to_zero (h : F.IsLogarithmic D A)
    (hn : (PowerSeries.coeff 0 A)^b = 0) (k : ℕ) {v : V} (hv : v ∈ F.step (-(k : ℤ))) :
    factors D (extra e b k) v ∈ F.step 0 := by
  induction k generalizing v with
  | zero => simpa [extra,factors] using hv
  | succ k ih =>
    rw [extra_succ,factors_append]
    apply ih
    have hu := h.raise hn hv
    rwa [Int.cast_neg,Int.cast_natCast,
      show -((k+1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega] at hu

/-- A nilpotent logarithmic frame over `ℂ((t))` yields a bounded absorbing
subset of the original rational module with the same zero multiplicity. -/
theorem Frame.IsLogarithmic.residueBound (h : F.IsLogarithmic D A)
    (hn : (PowerSeries.coeff 0 A)^b = 0) : ResidueBound D b := by
  refine ⟨F.step (-((e-1 : ℕ) : ℤ)),extra e b (e-1),F.step_bounded _,F.step_absorbs _,
    fun _ ha => extra_nonintegral (by omega : e-1 < e) ha,?_⟩
  intro v hv
  apply F.parameter_step
  rw [show -((e-1 : ℕ) : ℤ) + (e : ℤ) = 1 by omega,factors_append]
  simpa only [Int.cast_zero,zero_div,zero_add] using
    h.raise hn (h.raise_to_zero hn (e-1) hv)

/-- The same descent with the hypothesis stated on the variation of
the complete formal system for `A`, as opposed to the residue matrix. -/
theorem Frame.IsLogarithmic.residueBound_of_variation (h : F.IsLogarithmic D A)
    (hn : IsNilpotent (PowerSeries.coeff 0 A))
    (hv : ∀ Y : FormalNilpotentFundamental.LogSeries (Matrix (Fin d) (Fin d) ℂ),
      FormalNilpotentFundamental.derivative Y = FormalNilpotentFundamental.lift A * Y →
      (FormalNilpotentFundamental.variation^[b]) Y = 0) : ResidueBound D b :=
  h.residueBound ((FormalNilpotentFundamental.monodromy_bound_iff A hn b).mp hv)

/-- A full Laurent frame after some finite cyclic pullback, with regular
Euler matrix and residue killed by the indicated power. -/
def HasFrame (D : Connection QK V) (b : ℕ) : Prop :=
  ∃ (e : ℕ) (he : 0 < e) (n d : ℕ) (F : Frame he n d V)
    (A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)),
    F.IsLogarithmic D A ∧ (PowerSeries.coeff 0 A)^b = 0

theorem HasFrame.residueBound (h : HasFrame D b) : ResidueBound D b := by
  obtain ⟨_,_,_,_,_,_,h,hn⟩ := h
  exact h.residueBound hn

end
end BinomialPowerSums.GeometricObstruction.Ramified
