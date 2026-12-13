import BinomialPowerSums.CoincidentHigherIndependence

/-! # Recovery of original companions at arbitrary positive indices

The reference exponents three and four are used only as auxiliary
deformation series here. The final selected-exponent theorem places every
reported companion inside its prescribed recurrence range.
-/
namespace BinomialPowerSums.Coincident.HigherIndex
open PowerSeries Filter Companions PrimeJet SharedPrime CompanionJets HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem scaling_mem (j s : ℕ) (M : ℕ → ℕ) (k : ℕ) :
    scaling j s ∈ rationalRing M k :=
  mul_mem (C_mem _ M k) (mul_mem (inverse_mem 3 M k) (inverse_mem (s+1) M k))

theorem coordinate_mem (j s : ℕ) (hj : 0 < j) :
    coordinate j s ∈ rationalRing id (2*j-1) := by
  apply mul_mem (scaling_mem j s id (2*j-1))
  intro d
  filter_upwards [eventually_gt_atTop 2] with p ho hp hd n hn
  simp only [id] at hd hn ⊢
  unfold allowance
  split
  · exact le_of_eq (W_before 2 s j hp (by omega))
  · exact Nat.le_pred_of_lt (W_drop 2 s hp ho hj (show n < 2*p by omega))

theorem coordinates_mem {ι : Type*} (j : ℕ) (hj : 0 < j) (r : ι → ℕ) (o : Option ι) :
    coordinates j r o ∈ rationalRing id (2*j-1) := by
  cases o with
  | none => exact coordinate_mem j 3 hj
  | some i =>
    exact sub_mem (coordinate_mem j (r i-1) hj)
      (mul_mem (C_mem _ id (2*j-1)) (coordinate_mem j 3 hj))

private theorem lifted_seed_mem (r : ℕ) (hr : 3 ≤ r) :
    rationalLift (seed r) ∈ field seeds := by
  have he : seed r = F (r-1) := by rw [seed_eq,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [he,rationalLift_apply]
  exact seed_mem (by omega)

private theorem lifted_inverse_mem (r : ℕ) (hr : 3 ≤ r) :
    rationalLift (inverse r) ∈ field seeds := by
  have hm : rationalLift (inverse r)*rationalLift (seed r)=1 := by
    rw [← map_mul,inverse_seed,map_one]
  have he : rationalLift (inverse r)=(rationalLift (seed r))⁻¹ :=
    (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one hm)).mp hm
  exact Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ field seeds) he)
    (inv_mem (lifted_seed_mem r hr))

private theorem lifted_scaling_mem (j s : ℕ) (hs : 2 ≤ s) :
    rationalLift (scaling j s) ∈ field seeds := by
  rw [scaling,map_mul,map_mul,rationalLift_C]
  exact mul_mem (SubfieldClass.ratCast_mem (field seeds) _)
    (mul_mem (lifted_inverse_mem 3 (by decide)) (lifted_inverse_mem (s+1) (by omega)))

private theorem base_mem (A : Subalgebra (field seeds) (LaurentSeries ℂ))
    {z : LaurentSeries ℂ} (hz : z ∈ field seeds) : z ∈ A :=
  A.algebraMap_mem (⟨z,hz⟩ : field seeds)

private theorem lifted_C_mem (A : Subalgebra (field seeds) (LaurentSeries ℂ)) (q : ℚ) :
    rationalLift (C q) ∈ A := by
  rw [rationalLift_C]
  have h := A.algebraMap_mem (q : field seeds)
  rwa [map_ratCast] at h

private theorem lifted_coordinate_mem (A : Subalgebra (field seeds) (LaurentSeries ℂ))
    (j s : ℕ) (hs : 2 ≤ s) (h₃ : rationalLift (U 2 j) ∈ A)
    (hᵣ : rationalLift (U s j) ∈ A) : rationalLift (coordinate j s) ∈ A := by
  have hF (t : ℕ) (ht : 2 ≤ t) : rationalLift (F t) ∈ A := base_mem A (seed_mem ht)
  have hW : rationalLift (W 2 s j) ∈ A := by
    simp only [W,map_sub,map_mul,map_natCast]
    exact A.sub_mem (A.mul_mem (natCast_mem A _) (A.mul_mem (hF 2 (by decide)) hᵣ))
      (A.mul_mem (natCast_mem A _) (A.mul_mem (hF s hs) h₃))
  rw [coordinate,map_mul]
  exact A.mul_mem (base_mem A (lifted_scaling_mem j s hs)) hW

def originalFamily {ι : Type*} (j : ℕ) (r : ι → ℕ) : Option (Option ι) → LaurentSeries ℂ :=
  fun o ↦ o.elim (rationalLift (U 2 j))
    (fun o ↦ o.elim (rationalLift (U 3 j)) (fun i ↦ rationalLift (U (r i-1) j)))

private theorem original_transcendental {ι : Type*} (j : ℕ) (hj : 0 < j) (r : ι → ℕ) :
    Transcendental (Algebra.adjoin (field seeds)
      (Set.range fun o ↦ rationalLift (coordinates j r o))) (rationalLift (U 2 j)) := by
  apply over_adjoin
  apply (U_jump 2 hj).over_field tendsto_id
  rintro y (hy | ⟨o,rfl⟩)
  · exact seeds_uniform _ _ _ hy
  · exact ⟨coordinates j r o,coordinates_mem j hj r o,rfl⟩

/-- Finite recovery at any index at least two. The two reference rows
are auxiliary series, and need not lie in their recurrence ranges. -/
theorem finite_original_independent {ι : Type*} [Finite ι] (j : ℕ) (hj : 2 ≤ j)
    (r : ι → ℕ) (hr : ∀ i, 5 ≤ r i)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    AlgebraicIndependent (field seeds) (originalFamily j r) := by
  have hc := coordinates_independent j hj r hr hlin
  have hs := (hc.option_iff_transcendental (rationalLift (U 2 j))).mpr
    (original_transcendental j (by omega) r)
  apply independent_of_mem_adjoin hs
  let A := Algebra.adjoin (field seeds) (Set.range (originalFamily j r))
  have hu (o : Option (Option ι)) : originalFamily j r o ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self o)
  have hx : rationalLift (coordinate j 3) ∈ A :=
    lifted_coordinate_mem A j 3 (by decide) (hu none) (hu (some none))
  intro o
  cases o with
  | none => exact hu none
  | some o =>
    cases o with
    | none => exact hx
    | some i =>
      change rationalLift (affineCoordinate j (r i)) ∈ A
      rw [affineCoordinate,map_sub,map_mul]
      exact A.sub_mem (lifted_coordinate_mem A j (r i-1) (by have := hr i; omega)
        (hu none) (hu (some (some i)))) (A.mul_mem (lifted_C_mem A _) hx)

/-- The selected original companions are independent at every fixed
index at least two, including for infinite selections. -/
theorem companions_of_linearIndependent {ι : Type*} (j : ℕ) (hj : 2 ≤ j)
    (r : ι → ℕ) (hr : ∀ i, 5 ≤ r i)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    AlgebraicIndependent (field seeds) (fun i ↦ series (ordinaryCompanion (r i) j)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  have h := finite_original_independent j hj (fun i : t ↦ r i.val) (fun i ↦ hr i.val)
    (hlin.comp (fun i : t ↦ i.val) Subtype.val_injective)
  have hi := h.comp (fun i : t ↦ some (some i))
    ((Option.some_injective _).comp (Option.some_injective _))
  convert hi using 1
  funext i
  change series (ordinaryCompanion (r i.val) j) = rationalLift (U (r i.val-1) j)
  rw [rationalLift_apply,U,lift_mk,Nat.sub_add_cancel (by have := hr i.val; omega : 1 ≤ r i.val)]

end
end BinomialPowerSums.Coincident.HigherIndex
