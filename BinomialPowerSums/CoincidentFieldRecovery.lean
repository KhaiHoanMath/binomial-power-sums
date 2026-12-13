import BinomialPowerSums.CoincidentHigherRecovery

/-! # Recovery over larger arithmetically supported coefficient fields

The prime jump of the cubic reference row still separates it after
adjoining any family supported in the smaller denominator window.
The remaining coordinate changes use only seed-field coefficients.
-/

namespace BinomialPowerSums.Coincident.HigherIndex
open PowerSeries Filter Companions PrimeJet SharedPrime CompanionJets HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {S : Set (LaurentSeries ℂ)}

private theorem seed_in_field (r : ℕ) (hr : 3 ≤ r) :
    rationalLift (seed r) ∈ field seeds := by
  have he : seed r = F (r-1) := by
    rw [seed_eq,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [he,rationalLift_apply]
  exact seed_mem (by omega)

private theorem inverse_in_field (r : ℕ) (hr : 3 ≤ r) :
    rationalLift (inverse r) ∈ field seeds := by
  have hm : rationalLift (inverse r)*rationalLift (seed r)=1 := by
    rw [← map_mul,inverse_seed,map_one]
  have he : rationalLift (inverse r)=(rationalLift (seed r))⁻¹ :=
    (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one hm)).mp hm
  exact Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ field seeds) he)
    (inv_mem (seed_in_field r hr))

private theorem scaling_in_field (j s : ℕ) (hs : 2 ≤ s) :
    rationalLift (scaling j s) ∈ field seeds := by
  rw [scaling,map_mul,map_mul,rationalLift_C]
  exact mul_mem (SubfieldClass.ratCast_mem (field seeds) _)
    (mul_mem (inverse_in_field 3 (by decide)) (inverse_in_field (s+1) (by omega)))

private theorem base_in_algebra (hseed : field seeds ≤ field S)
    (A : Subalgebra (field S) (LaurentSeries ℂ))
    {z : LaurentSeries ℂ} (hz : z ∈ field seeds) : z ∈ A :=
  A.algebraMap_mem (⟨z,hseed hz⟩ : field S)

private theorem constant_in_algebra (A : Subalgebra (field S) (LaurentSeries ℂ)) (q : ℚ) :
    rationalLift (C q) ∈ A := by
  rw [rationalLift_C]
  have h := A.algebraMap_mem (q : field S)
  rwa [map_ratCast] at h

private theorem coordinate_in_algebra (hseed : field seeds ≤ field S)
    (A : Subalgebra (field S) (LaurentSeries ℂ))
    (j s : ℕ) (hs : 2 ≤ s) (h₃ : rationalLift (U 2 j) ∈ A)
    (hᵣ : rationalLift (U s j) ∈ A) : rationalLift (coordinate j s) ∈ A := by
  have hF (t : ℕ) (ht : 2 ≤ t) : rationalLift (F t) ∈ A :=
    base_in_algebra hseed A (seed_mem ht)
  have hW : rationalLift (W 2 s j) ∈ A := by
    simp only [W,map_sub,map_mul,map_natCast]
    exact A.sub_mem (A.mul_mem (natCast_mem A _) (A.mul_mem (hF 2 (by decide)) hᵣ))
      (A.mul_mem (natCast_mem A _) (A.mul_mem (hF s hs) h₃))
  rw [coordinate,map_mul]
  exact A.mul_mem (base_in_algebra hseed A (scaling_in_field j s hs)) hW

private theorem original_transcendental_over {ι : Type*} (j : ℕ) (hj : 0 < j)
    (r : ι → ℕ) (hS : ∀ y ∈ S, Supported id (2*j-1) y) :
    Transcendental (Algebra.adjoin (field S)
      (Set.range fun o ↦ rationalLift (coordinates j r o))) (rationalLift (U 2 j)) := by
  apply over_adjoin
  apply (U_jump 2 hj).over_field tendsto_id
  rintro y (hy | ⟨o,rfl⟩)
  · exact hS y hy
  · exact ⟨coordinates j r o,coordinates_mem j hj r o,rfl⟩

/-- Coordinate independence recovers all original rows over any field
containing the seed field whose generators obey the smaller prime window. -/
theorem finite_original_independent_over {ι : Type*} [Finite ι]
    (j : ℕ) (hj : 0 < j) (r : ι → ℕ) (hr : ∀ i, 5 ≤ r i)
    (hseed : field seeds ≤ field S)
    (hS : ∀ y ∈ S, Supported id (2*j-1) y)
    (hc : AlgebraicIndependent (field S) (fun o ↦ rationalLift (coordinates j r o))) :
    AlgebraicIndependent (field S) (originalFamily j r) := by
  have hs := (hc.option_iff_transcendental (rationalLift (U 2 j))).mpr
    (original_transcendental_over j hj r hS)
  apply independent_of_mem_adjoin hs
  let A := Algebra.adjoin (field S) (Set.range (originalFamily j r))
  have hu (o : Option (Option ι)) : originalFamily j r o ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self o)
  have hx : rationalLift (coordinate j 3) ∈ A :=
    coordinate_in_algebra hseed A j 3 (by decide) (hu none) (hu (some none))
  intro o
  cases o with
  | none => exact hu none
  | some o =>
    cases o with
    | none => exact hx
    | some i =>
      change rationalLift (affineCoordinate j (r i)) ∈ A
      rw [affineCoordinate,map_sub,map_mul]
      exact A.sub_mem (coordinate_in_algebra hseed A j (r i-1) (by have := hr i; omega)
        (hu none) (hu (some (some i)))) (A.mul_mem (constant_in_algebra A _) hx)

/-- Infinite recovery is obtained by restricting each polynomial relation
to its finite set of selected exponents. -/
theorem companions_of_coordinates_over {ι : Type*}
    (j : ℕ) (hj : 0 < j) (r : ι → ℕ) (hr : ∀ i, 5 ≤ r i)
    (hseed : field seeds ≤ field S)
    (hS : ∀ y ∈ S, Supported id (2*j-1) y)
    (hc : AlgebraicIndependent (field S) (fun o ↦ rationalLift (coordinates j r o))) :
    AlgebraicIndependent (field S) (fun i ↦ series (ordinaryCompanion (r i) j)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  have hct : AlgebraicIndependent (field S)
      (fun o ↦ rationalLift (coordinates j (fun i : t ↦ r i.val) o)) := by
    convert hc.comp (Option.map (fun i : t ↦ i.val))
      (Option.map_injective Subtype.val_injective) using 1
    funext o
    cases o <;> rfl
  have h := finite_original_independent_over j hj (fun i : t ↦ r i.val)
    (fun i ↦ hr i.val) hseed hS hct
  have hi := h.comp (fun i : t ↦ some (some i))
    ((Option.some_injective _).comp (Option.some_injective _))
  convert hi using 1
  funext i
  change series (ordinaryCompanion (r i.val) j) = rationalLift (U (r i.val-1) j)
  rw [rationalLift_apply,U,lift_mk,Nat.sub_add_cancel (by have := hr i.val; omega : 1 ≤ r i.val)]

end
end BinomialPowerSums.Coincident.HigherIndex
