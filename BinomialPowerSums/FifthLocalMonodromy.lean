import BinomialPowerSums.HigherRegularSingular
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A formal logarithmic solution at the fifth-power conifold

The coordinate is `x = 32 z - 1`. After multiplying the ordinary
fifth-power differential operator by `65536 x³`, its Euler rows are the
polynomials below. Their indicial polynomial has roots `0,1,1,2`.

We construct three independent Taylor solutions and a fourth solution
containing one logarithm. Translation of that logarithm is a nonidentity
rank-one unipotent on their solution space. This is a formal local result;
it does not assume or assert a global differential Galois group.
-/

namespace BinomialPowerSums.FifthLocal

open Polynomial RegularSingular
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Euler rows of the conifold equation in `x=32z-1`. -/
def rows : ℕ → Polynomial K
  | 0 => -4159375 * X * (X-1)^2 * (X-2)
  | 1 => -75625 * X * (X-1) * (232*X^2-336*X+203)
  | 2 => -275 * X * (103804*X^3-90360*X^2+96311*X-24120)
  | 3 => -21922360*X^4-16672840*X^3-20232455*X^2-6885575*X-1200375
  | 4 => -7550314*X^4-19126272*X^3-19930111*X^2-10586758*X-2192795
  | 5 => -749656*X^4-3789272*X^3-6078249*X^2-4043723*X-985350
  | 6 => 38316*X^4+131416*X^3+138521*X^2+56796*X+6890
  | 7 => -456*X^4-1240*X^3-1405*X^2-785*X-179
  | 8 => (X+1)^4
  | _ => 0

omit [CharZero K] in
theorem indicial (a : K) : (rows 0).eval a = -4159375*a*(a-1)^2*(a-2) := by
  simp [rows]

omit [CharZero K] in
theorem initial_rows (n : ℕ) (hn : n < 3) (k : ℕ) (hk : k ≤ n) :
    (rows (n-k) : Polynomial K).eval (k : K) = 0 := by
  interval_cases n <;> interval_cases k <;> norm_num [rows]

theorem diagonal_ne_zero (n : ℕ) (hn : 3 ≤ n) : (rows 0 : Polynomial K).eval (n : K) ≠ 0 := by
  have h0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (n : K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have h2 : (n : K)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 2 by omega))
  rw [indicial]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) (pow_ne_zero _ h1)) h2

/-- The Taylor solution with specified first three coefficients. -/
def taylor (a : Fin 3 → K) : ℕ → K := solve rows 3 a 0

omit [CharZero K] in
@[simp] theorem taylor_initial (a : Fin 3 → K) (n : Fin 3) : taylor a n.val = a n :=
  solve_initial rows 3 a 0 n

omit [CharZero K] in
theorem taylor_initial_lt (a : Fin 3 → K) (n : ℕ) (hn : n < 3) :
    taylor a n = a ⟨n,hn⟩ := taylor_initial a ⟨n,hn⟩

@[simp] theorem action_taylor (a : Fin 3 → K) : action rows (taylor a) = 0 :=
  action_solve rows 3 initial_rows diagonal_ne_zero a 0 (by simp)

theorem taylor_unique {u v : ℕ → K} (hu : action rows u = 0) (hv : action rows v = 0)
    (hi : ∀ n < 3, u n = v n) : u = v :=
  eq_of_initial_of_action rows 3 diagonal_ne_zero hi (hu.trans hv.symm)

/-- The Taylor solution depends linearly on the initial data. -/
def taylorMap : (Fin 3 → K) →ₗ[K] (ℕ → K) where
  toFun := taylor
  map_add' a b := by
    apply taylor_unique (action_taylor _) (by simp)
    intro n hn
    simp [taylor_initial_lt _ n hn]
  map_smul' c a := by
    apply taylor_unique (action_taylor _) (by simp)
    intro n hn
    simp [taylor_initial_lt _ n hn]

/-- The logarithmic coefficient is uniquely normalized by its linear term. -/
def logCoefficient : ℕ → K := taylor ![0,1,-9/10]

omit [CharZero K] in
@[simp] theorem logCoefficient_zero : (logCoefficient 0 : K) = 0 := by
  exact taylor_initial _ (0 : Fin 3)

omit [CharZero K] in
@[simp] theorem logCoefficient_one : (logCoefficient 1 : K) = 1 := by
  exact taylor_initial _ (1 : Fin 3)

omit [CharZero K] in
@[simp] theorem logCoefficient_two : (logCoefficient 2 : K) = -9/10 := by
  exact taylor_initial _ (2 : Fin 3)

@[simp] theorem action_logCoefficient : action rows (logCoefficient : ℕ → K) = 0 :=
  action_taylor _

theorem correction_zero (u : ℕ → K) : logCorrection rows u 0 = 8318750*u 0 := by
  norm_num [logCorrection, action, rows, Fin.sum_univ_succ, Polynomial.derivative_mul,
    Polynomial.derivative_pow]

theorem correction_one (u : ℕ → K) : logCorrection rows u 1 = 15351875*u 0 := by
  norm_num [logCorrection, action, rows, Fin.sum_univ_succ, Polynomial.derivative_mul,
    Polynomial.derivative_pow]

theorem correction_two (u : ℕ → K) :
    logCorrection rows u 2 = 6633000*u 0-7486875*u 1-8318750*u 2 := by
  norm_num [logCorrection, action, rows, Fin.sum_univ_succ, Polynomial.derivative_mul,
    Polynomial.derivative_pow]
  ring

theorem correction_logCoefficient_initial (n : ℕ) (hn : n < 3) :
    logCorrection rows (logCoefficient : ℕ → K) n = 0 := by
  interval_cases n
  · simp [correction_zero]
  · simp [correction_one]
  · rw [correction_two]
    norm_num

/-- The regular part of the normalized logarithmic solution; its first three
Taylor coefficients are zero. -/
def logRegular : ℕ → K := solve rows 3 0 (-logCorrection rows logCoefficient)

omit [CharZero K] in
theorem logRegular_initial (n : Fin 3) : (logRegular n.val : K) = 0 :=
  solve_initial rows 3 0 _ n

omit [CharZero K] in
theorem logRegular_initial_lt (n : ℕ) (hn : n < 3) : (logRegular n : K) = 0 :=
  logRegular_initial ⟨n,hn⟩

theorem action_logRegular : action rows (logRegular : ℕ → K) = -logCorrection rows logCoefficient :=
  action_solve rows 3 initial_rows diagonal_ne_zero 0 _ (by
    intro n hn
    simp [correction_logCoefficient_initial n hn])

/-- The actual constructed fourth solution `logRegular+logCoefficient log x`. -/
def logarithmicSolution : (ℕ → K) × (ℕ → K) := (logRegular,logCoefficient)

theorem logarithmicSolution_satisfies : logAction rows (logarithmicSolution : (ℕ → K) × (ℕ → K)) = 0 := by
  ext n <;> simp [logarithmicSolution, logAction, action_logRegular]

/-- Every degree-at-most-one logarithmic solution has logarithmic coefficient
equal to a scalar multiple of the explicitly constructed one. -/
theorem logarithmic_coefficient_classification {p : (ℕ → K) × (ℕ → K)}
    (hp : logAction rows p = 0) : p.2 = p.2 1 • logCoefficient := by
  have hp1 : action rows p.1 + logCorrection rows p.2 = 0 := congrArg Prod.fst hp
  have hp2 : action rows p.2 = 0 := congrArg Prod.snd hp
  have hzero : p.2 0 = 0 := by
    have hh := congrFun hp1 0
    change action rows p.1 0 + logCorrection rows p.2 0 = 0 at hh
    rw [action_initial rows 3 initial_rows p.1 0 (by decide), correction_zero, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have htwo : p.2 2 = (-9/10 : K) * p.2 1 := by
    have hh := congrFun hp1 2
    change action rows p.1 2 + logCorrection rows p.2 2 = 0 at hh
    rw [action_initial rows 3 initial_rows p.1 2 (by decide), correction_two, hzero] at hh
    linear_combination (-1/8318750 : K) * hh
  apply taylor_unique hp2 (by simp)
  intro n hn
  interval_cases n
  · simp [hzero]
  · simp
  · simp [htwo, mul_comm]

/-- The local solution space in the faithful model `u+v log x`. -/
def solutionSpace : Submodule K ((ℕ → K) × (ℕ → K)) :=
  (logAction rows).ker

/-- All four free constants give a solution. -/
def build (a : Fin 4 → K) : (ℕ → K) × (ℕ → K) :=
  (taylor (fun i => a i.castSucc) + a 3 • logRegular, a 3 • logCoefficient)

theorem build_satisfies (a : Fin 4 → K) : logAction rows (build a) = 0 := by
  ext n <;> simp [build, logAction, action_logRegular]

/-- Its four initial data are arbitrary. -/
def coordinates (p : (ℕ → K) × (ℕ → K)) : Fin 4 → K := ![p.1 0,p.1 1,p.1 2,p.2 1]

omit [CharZero K] in
theorem coordinates_build (a : Fin 4 → K) : coordinates (build a) = a := by
  ext i
  fin_cases i <;>
    simp [coordinates, build, taylor_initial_lt, logRegular_initial_lt]

theorem build_coordinates {p : (ℕ → K) × (ℕ → K)} (hp : logAction rows p = 0) :
    build (coordinates p) = p := by
  have hv := logarithmic_coefficient_classification hp
  have hs := build_satisfies (coordinates p)
  have hi := coordinates_build (coordinates p)
  apply Prod.ext
  · apply eq_of_initial_of_action rows 3 diagonal_ne_zero
    · intro n hn
      interval_cases n
      · exact congrFun hi 0
      · exact congrFun hi 1
      · exact congrFun hi 2
    · have hs1 := congrArg Prod.fst hs
      have hp1 := congrArg Prod.fst hp
      change action rows (build (coordinates p)).1 + logCorrection rows (build (coordinates p)).2 = 0 at hs1
      change action rows p.1 + logCorrection rows p.2 = 0 at hp1
      have he : (build (coordinates p)).2 = p.2 := hv.symm
      rw [he] at hs1
      exact add_right_cancel (hs1.trans hp1.symm)
  · exact hv.symm

/-- The constructed local solution space has exactly four free constants. -/
def solutionEquiv : (Fin 4 → K) ≃ₗ[K] (solutionSpace : Submodule K ((ℕ → K) × (ℕ → K))) where
  toFun a := ⟨build a,build_satisfies a⟩
  invFun p := coordinates p.val
  left_inv a := coordinates_build a
  right_inv p := Subtype.ext (build_coordinates p.property)
  map_add' a b := by
    apply Subtype.ext
    have ht : taylor (fun i => a i.castSucc + b i.castSucc) =
        taylor (fun i => a i.castSucc) + taylor (fun i => b i.castSucc) :=
      (taylorMap : (Fin 3 → K) →ₗ[K] (ℕ → K)).map_add
        (fun i => a i.castSucc) (fun i => b i.castSucc)
    ext n <;> simp [build, ht, add_smul, add_add_add_comm]
  map_smul' c a := by
    apply Subtype.ext
    have ht : taylor (fun i => c * a i.castSucc) = c • taylor (fun i => a i.castSucc) :=
      (taylorMap : (Fin 3 → K) →ₗ[K] (ℕ → K)).map_smul c (fun i => a i.castSucc)
    ext n <;> simp [build, ht, smul_add, mul_assoc]

theorem solutionSpace_finrank :
    Module.finrank K (solutionSpace : Submodule K ((ℕ → K) × (ℕ → K))) = 4 := by
  rw [← solutionEquiv.finrank_eq]
  simp

omit [CharZero K] in
/-- Logarithm translation preserves the local solution space. -/
theorem translation_mem {p : (ℕ → K) × (ℕ → K)} (hp : p ∈ solutionSpace) :
    logTranslation p ∈ solutionSpace := by
  change logAction rows (logTranslation p) = 0
  rw [logAction_translation, hp]
  exact logTranslation.map_zero

/-- The variation on the local solution space, with its faithful ambient
two-coefficient representation. -/
def variation : (solutionSpace : Submodule K ((ℕ → K) × (ℕ → K))) →ₗ[K]
    ((ℕ → K) × (ℕ → K)) :=
  ((logTranslation (K := K)).toLinearMap - LinearMap.id).comp solutionSpace.subtype

theorem variation_formula (p : (solutionSpace : Submodule K ((ℕ → K) × (ℕ → K)))) :
    variation p = p.val.2 1 • (logCoefficient,0) := by
  have hh := logarithmic_coefficient_classification p.property
  ext n
  · change p.val.1 n + p.val.2 n - p.val.1 n = p.val.2 1 * logCoefficient n
    rw [add_sub_cancel_left]
    exact congrFun hh n
  · simp [variation, logTranslation]

theorem logCoefficient_ne_zero : (logCoefficient : ℕ → K) ≠ 0 := by
  intro hh
  have h := congrFun hh 1
  simp at h

/-- The image of monodromy minus the identity is exactly one line. -/
theorem variation_range : LinearMap.range (variation (K := K)) =
    Submodule.span K {((logCoefficient,0) : (ℕ → K) × (ℕ → K))} := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨p.val.2 1,(variation_formula p).symm⟩
  · intro hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c • ⟨logarithmicSolution,logarithmicSolution_satisfies⟩,?_⟩
    rw [map_smul, variation_formula]
    simp [logarithmicSolution]

/-- Exact rank one; in particular the local logarithmic monodromy is
nonidentity, without a numerical connection-matrix assumption. -/
theorem variation_rank : Module.finrank K (LinearMap.range (variation (K := K))) = 1 := by
  rw [variation_range]
  exact finrank_span_singleton (by
    intro h
    exact logCoefficient_ne_zero (congrArg Prod.fst h))

theorem variation_nonzero : variation (K := K) ≠ 0 := by
  intro hz
  have hh := congrArg (fun T => T ⟨logarithmicSolution,logarithmicSolution_satisfies⟩) hz
  rw [variation_formula] at hh
  have h := congrArg Prod.fst hh
  exact logCoefficient_ne_zero (by simpa [logarithmicSolution] using h)

omit [CharZero K] in
theorem variation_square_zero (p : (solutionSpace : Submodule K ((ℕ → K) × (ℕ → K)))) :
    logTranslation (variation p) - variation p = 0 :=
  logTranslation_square_zero p.val

end
end BinomialPowerSums.FifthLocal
