import BinomialPowerSums.SeedBesselCompanionContinuation

/-!
# Scalar compatibility of the actual Bessel construction

Coefficient extension commutes with factorial restoration, the canonical
complete Bessel lifting, and the actual primitive products. In particular
the exact rational companion identities remain identities of the actual
Bessel products over every characteristic-zero coefficient field.
-/

namespace BinomialPowerSums.SeedScalarCompatibilityContinuation

open Polynomial Finset Companions SeedFactorialContinuation
  SeedBesselBasisContinuation SeedBesselProductContinuation
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K L : Type*} [Field K] [Field L]

/-- Coefficientwise extension of a formal logarithmic series. -/
def mapSeries (f : K →+* L) (u : LogSeries K) : LogSeries L :=
  fun n => Polynomial.map f (u n)

theorem polynomial_map_smul (f : K →+* L) (c : K) (p : K[X]) :
    Polynomial.map f (c • p) = f c • Polynomial.map f p := by
  simp only [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]

theorem polynomial_map_derivative (f : K →+* L) (p : K[X]) :
    Polynomial.map f (derivative p) = derivative (Polynomial.map f p) := by
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_derivative, map_mul,
    map_add, map_natCast, map_one]

theorem polynomial_map_iterate_derivative (f : K →+* L) (p : K[X]) (k : ℕ) :
    Polynomial.map f (derivative^[k] p) = derivative^[k] (Polynomial.map f p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', polynomial_map_derivative, ih,
      Function.iterate_succ_apply']

theorem polynomial_map_action (f : K →+* L) (q p : K[X]) :
    Polynomial.map f (action q p) = action (Polynomial.map f q) (Polynomial.map f p) := by
  induction q using Polynomial.induction_on' with
  | add q t hq ht =>
    rw [action_add, Polynomial.map_add, hq, ht, Polynomial.map_add, action_add]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, action_mul, action_C, action_X_pow,
      polynomial_map_smul, polynomial_map_iterate_derivative]

theorem polynomial_map_falling (f : K →+* L) (a : K) (d : ℕ) :
    Polynomial.map f (falling a d) = falling (f a) d := by
  induction d with
  | zero => simp [falling]
  | succ d ih =>
    rw [falling_succ, Polynomial.map_mul, ih, falling_succ]
    simp

theorem polynomial_map_factorial (f : K →+* L) (n : ℕ) :
    Polynomial.map f (factorialPolynomial (K := K) n) =
      factorialPolynomial (K := L) n := by
  simpa only [factorialPolynomial, map_natCast] using
    polynomial_map_falling f (n : K) n

theorem mapSeries_restore (f : K →+* L) (r : ℕ) (u : LogSeries K) :
    mapSeries f (restore r u) = restore r (mapSeries f u) := by
  funext n
  simp only [mapSeries, restore, polynomial_map_action,
    Polynomial.map_pow, polynomial_map_factorial]

theorem mapSeries_add (f : K →+* L) (u v : LogSeries K) :
    mapSeries f (u + v) = mapSeries f u + mapSeries f v := by
  funext n
  simp only [mapSeries, Pi.add_apply, Polynomial.map_add]

theorem mapSeries_sum {ι : Type*} (f : K →+* L) (s : Finset ι)
    (u : ι → LogSeries K) :
    mapSeries f (∑ i ∈ s, u i) = ∑ i ∈ s, mapSeries f (u i) := by
  funext n
  simp only [mapSeries, Finset.sum_apply, Polynomial.map_sum]

theorem mapSeries_smul (f : K →+* L) (c : K) (u : LogSeries K) :
    mapSeries f (c • u) = f c • mapSeries f u := by
  funext n
  simp only [mapSeries, Pi.smul_apply, polynomial_map_smul]

variable [CharZero K] [CharZero L]

/-- Uniqueness of the complete factorial lift proves its scalar compatibility. -/
theorem mapSeries_lift (f : K →+* L) (r : ℕ) (ε : K) (p : K[X]) :
    mapSeries f (lift r ε p) = lift r (f ε) (Polynomial.map f p) := by
  apply restore_injective r
  rw [← mapSeries_restore]
  funext n
  simp only [mapSeries, restore_lift, polynomial_map_smul, map_pow]

omit [CharZero K] [CharZero L] in
theorem polynomial_map_dividedPower (f : K →+* L) (a : ℕ) :
    Polynomial.map f (dividedPower (K := K) a) = dividedPower (K := L) a := by
  simp only [dividedPower, polynomial_map_smul, map_inv₀, map_natCast,
    Polynomial.map_pow, Polynomial.map_X]

theorem mapSeries_basisSeries (f : K →+* L) (r : ℕ) (ε : K) (a : ℕ) :
    mapSeries f (basisSeries r ε a) = basisSeries r (f ε) a := by
  rw [basisSeries, mapSeries_lift, polynomial_map_dividedPower, basisSeries]

omit [CharZero K] [CharZero L] in
theorem mapSeries_convolution (f : K →+* L) (u v : LogSeries K) :
    mapSeries f (convolution u v) = convolution (mapSeries f u) (mapSeries f v) := by
  funext n
  simp only [mapSeries, convolution, Polynomial.map_sum, Polynomial.map_mul]

/-- The primitive products are the coefficient extension of the same
canonical products, rather than a separately postulated realization. -/
theorem mapSeries_primitive (f : K →+* L) (r : ℕ) (ε : K) (j : ℕ) :
    mapSeries f (primitive r ε j) = primitive r (f ε) j := by
  simp only [primitive, mapSeries_sum, mapSeries_smul, mapSeries_convolution,
    mapSeries_basisSeries, map_one, map_neg, map_pow]

theorem mapSeries_restored_primitive (f : K →+* L) (r : ℕ) (ε : K) (j : ℕ) :
    mapSeries f (restore r (primitive r ε j)) = restore r (primitive r (f ε) j) := by
  rw [mapSeries_restore, mapSeries_primitive]

/-- Rational-coordinate independence survives every characteristic-zero
coefficient extension, proved by rational basis coordinate functionals. -/
theorem independent_cast {ι κ : Type*} [Fintype ι]
    (a : ι → κ → ℚ) (ha : LinearIndependent ℚ a) :
    LinearIndependent K (fun i x => (a i x : K)) := by
  classical
  rw [Fintype.linearIndependent_iff] at ha ⊢
  intro c hc i
  let b := Module.Basis.ofVectorSpace ℚ K
  apply b.repr.injective
  apply Finsupp.ext
  intro t
  let φ : K →ₗ[ℚ] ℚ := (Finsupp.lapply t).comp b.repr.toLinearMap
  have hrel : (∑ j, φ (c j) • a j) = 0 := by
    funext n
    have hn := congrArg φ (congrFun hc n)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      map_sum, map_zero] at hn
    have hm (j : ι) : φ (c j * (a j n : K)) = φ (c j) * a j n := by
      simpa only [Rat.smul_def, smul_eq_mul, mul_comm, RingHom.id_apply] using
        φ.map_smul (a j n) (c j)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hm] using hn
  have ht := ha (fun j => φ (c j)) hrel i
  change b.repr (c i) t = 0 at ht
  simpa only [map_zero, Finsupp.zero_apply] using ht

/-- All scalar coefficients of a formal logarithmic series. -/
def coefficientEmbedding : LogSeries K →ₗ[K] (ℕ × ℕ → K) where
  toFun u nk := (u nk.1).coeff nk.2
  map_add' u v := by funext nk; exact Polynomial.coeff_add _ _ _
  map_smul' c u := by
    funext nk
    simp only [Pi.smul_apply, Polynomial.coeff_smul, RingHom.id_apply]

omit [CharZero K] in
theorem coefficientEmbedding_injective : Function.Injective (coefficientEmbedding (K := K)) := by
  intro u v h
  funext n
  apply Polynomial.ext
  intro k
  exact congrFun h (n,k)

theorem independent_mapSeries {ι : Type*} [Fintype ι]
    (u : ι → LogSeries ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent K (fun i => mapSeries (Rat.castHom K) (u i)) := by
  have hq : LinearIndependent ℚ (fun i (nk : ℕ × ℕ) => (u i nk.1).coeff nk.2) :=
    hu.map' (coefficientEmbedding (K := ℚ)) (LinearMap.ker_eq_bot.mpr coefficientEmbedding_injective)
  have hk := independent_cast (K := K) (fun i (nk : ℕ × ℕ) => (u i nk.1).coeff nk.2) hq
  apply LinearIndependent.of_comp (f := coefficientEmbedding (K := K))
  change LinearIndependent K (fun i (nk : ℕ × ℕ) =>
    (Polynomial.map (Rat.castHom K) (u i nk.1)).coeff nk.2)
  simpa only [Polynomial.coeff_map, Rat.coe_castHom] using hk

/-- Every restored primitive row identity holds in any characteristic-zero field. -/
theorem restore_primitive_eq_row (r : ℕ) (e : ℤ) (j n : ℕ) :
    restore r (primitive r (e : K) j) n =
      Polynomial.C (((-1 : ℚ)^j *
        PowerSeries.coeff j (row e r n reciprocalWeight) : ℚ) : K) := by
  have h := congrArg (Polynomial.map (Rat.castHom K))
    (SeedBesselCompanionContinuation.restore_primitive_eq_row r e j n)
  have hm := congrFun
    (mapSeries_restored_primitive (Rat.castHom K) r (e : ℚ) j) n
  change Polynomial.map (Rat.castHom K) (restore r (primitive r (e : ℚ) j) n) = _ at hm
  rw [hm] at h
  simpa only [map_intCast, Polynomial.map_C, Rat.coe_castHom] using h

/-- Every ordinary companion is an actual restored complex or characteristic-zero
Bessel primitive, with all initial coefficients retained. -/
theorem restore_ordinary_primitive (r j n : ℕ) :
    restore r (primitive r (1 : K) (2*j)) n =
      Polynomial.C (ordinaryCompanion r j n : K) := by
  have h := congrArg (Polynomial.map (Rat.castHom K))
    (SeedBesselCompanionContinuation.restore_ordinary_primitive r j n)
  have hm := congrFun
    (mapSeries_restored_primitive (Rat.castHom K) r (1 : ℚ) (2*j)) n
  change Polynomial.map (Rat.castHom K) (restore r (primitive r (1 : ℚ) (2*j)) n) = _ at hm
  rw [hm] at h
  simpa only [map_one, Polynomial.map_C, Rat.coe_castHom] using h

/-- The signed even pullback also commutes with coefficient extension. -/
theorem restore_alternating_primitive (r j n : ℕ) :
    (-1 : K)^n • restore r (primitive r (-1 : K) (2*j)) (2*n) =
      Polynomial.C (alternatingCompanion r j n : K) := by
  have h := congrArg (Polynomial.map (Rat.castHom K))
    (SeedBesselCompanionContinuation.restore_alternating_primitive r j n)
  have hm := congrFun
    (mapSeries_restored_primitive (Rat.castHom K) r (-1 : ℚ) (2*j)) (2*n)
  change Polynomial.map (Rat.castHom K)
    (restore r (primitive r (-1 : ℚ) (2*j)) (2*n)) = _ at hm
  rw [polynomial_map_smul, hm] at h
  simpa only [map_neg, map_one, map_pow, Polynomial.map_C, Rat.coe_castHom] using h

end
end BinomialPowerSums.SeedScalarCompatibilityContinuation
