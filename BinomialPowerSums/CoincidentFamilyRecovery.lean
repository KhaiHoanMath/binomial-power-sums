import BinomialPowerSums.CoincidentAffineFamily
import BinomialPowerSums.CoincidentFourRecovery

/-! # Recovering an arbitrary finite family of actual first companions

All coordinate changes use coefficients in the field of the seed derivatives.
The original exponent-three companion has a larger denominator weight and
supplies one further transcendental element. No bound on the tuple length
appears in the recovery argument.
-/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open PowerSeries Filter Companions PrimeJet SharedPrime CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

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

private theorem lifted_scaling_mem (s : ℕ) (hs : 2 ≤ s) :
    rationalLift (scaling s) ∈ field seeds := by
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

private theorem lifted_Y_mem (A : Subalgebra (field seeds) (LaurentSeries ℂ))
    (s : ℕ) (hs : 2 ≤ s) (h₃ : rationalLift (U 2 1) ∈ A)
    (hᵣ : rationalLift (U s 1) ∈ A) : rationalLift (Y s) ∈ A := by
  have hF (t : ℕ) (ht : 2 ≤ t) : rationalLift (F t) ∈ A :=
    base_mem A (seed_mem ht)
  have hW : rationalLift (W 2 s 1) ∈ A := by
    simp only [W,map_sub,map_mul,map_natCast]
    exact A.sub_mem (A.mul_mem (natCast_mem A _) (A.mul_mem (hF 2 (by decide)) hᵣ))
      (A.mul_mem (natCast_mem A _) (A.mul_mem (hF s hs) h₃))
  rw [Y,map_mul]
  exact A.mul_mem (base_mem A (lifted_scaling_mem s hs)) hW

/-- Exponents three and four, followed by the selected exponents. -/
def firstCompanionFamily {ι : Type*} (r : ι → ℕ) : Option (Option ι) → LaurentSeries ℂ :=
  fun o ↦ o.elim (rationalLift (U 2 1))
    (fun o ↦ o.elim (rationalLift (U 3 1)) (fun i ↦ rationalLift (U (r i-1) 1)))

private def coordinateFamily {ι : Type*} (r : ι → ℕ) : Option ι → LaurentSeries ℂ :=
  fun o ↦ o.elim (rationalLift x) (fun i ↦ rationalLift (affineCompanion (r i)))

private theorem coordinate_supported {ι : Type*} (r : ι → ℕ) (o : Option ι) :
    Supported id 1 (coordinateFamily r o) := by
  cases o with
  | none => exact ⟨x,Y_mem 3,rfl⟩
  | some i =>
    refine ⟨affineCompanion (r i),?_,rfl⟩
    exact sub_mem (Y_mem (r i-1)) (mul_mem (C_mem _ id 1) (Y_mem 3))

private theorem original_transcendental_family {ι : Type*} (r : ι → ℕ) :
    Transcendental (Algebra.adjoin (field seeds) (Set.range (coordinateFamily r)))
      (rationalLift (U 2 1)) := by
  apply over_adjoin
  apply (U_jump 2 (by decide : 0 < 1)).over_field tendsto_id
  rintro y (hy | ⟨o,rfl⟩)
  · exact seeds_uniform _ _ _ hy
  · exact coordinate_supported r o

/-- Finite recovery is uniform in the number and sizes of the selected
exponents. Its hypothesis is ordinary rational linear independence of the
explicit harmonic invariants, discharged by the rank-selection theorem. -/
theorem finite_first_companions_of_linearIndependent {ι : Type*} [Finite ι]
    (r : ι → ℕ) (hr : ∀ i, 5 ≤ r i)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    AlgebraicIndependent (field seeds) (firstCompanionFamily r) := by
  have hc : AlgebraicIndependent (field seeds) (coordinateFamily r) :=
    affine_coordinates_independent r hr hlin
  have hs := (hc.option_iff_transcendental (rationalLift (U 2 1))).mpr
    (original_transcendental_family r)
  apply independent_of_mem_adjoin hs
  let A := Algebra.adjoin (field seeds) (Set.range (firstCompanionFamily r))
  have hu (o : Option (Option ι)) : firstCompanionFamily r o ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self o)
  have hx : rationalLift x ∈ A := lifted_Y_mem A 3 (by decide) (hu none) (hu (some none))
  intro o
  cases o with
  | none => exact hu none
  | some o =>
    cases o with
    | none => exact hx
    | some i =>
      change rationalLift (affineCompanion (r i)) ∈ A
      rw [affineCompanion,map_sub,map_mul]
      exact A.sub_mem (lifted_Y_mem A (r i-1) (by have := hr i; omega)
        (hu none) (hu (some (some i)))) (A.mul_mem (lifted_C_mem A _) hx)

/-- The fixed cubic and quartic may also be retained in an infinite
selection. Every finite relation uses only finitely many selected exponents. -/
theorem full_first_family_of_linearIndependent {ι : Type*} (r : ι → ℕ)
    (hr : ∀ i, 5 ≤ r i)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    AlgebraicIndependent (field seeds) (firstCompanionFamily r) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set ι := (fun i ↦ some (some i)) ⁻¹' s
  have ht : t.Finite := Set.Finite.preimage
    (((Option.some_injective _).comp (Option.some_injective _)).injOn) hs
  let : Fintype t := ht.fintype
  let q : s → Option (Option t)
    | ⟨none,_⟩ => none
    | ⟨some none,_⟩ => some none
    | ⟨some (some i),hi⟩ => some (some ⟨i,hi⟩)
  have hq (z : s) : Option.map (Option.map Subtype.val) (q z) = z.val := by
    rcases z with ⟨(_|(_|i)),hz⟩ <;> rfl
  have hiq : Function.Injective q := by
    intro z w he
    apply Subtype.ext
    rw [← hq z,← hq w,he]
  have h := finite_first_companions_of_linearIndependent
    (fun i : t ↦ r i.val) (fun i ↦ hr i.val)
    (hlin.comp (fun i : t ↦ i.val) Subtype.val_injective)
  convert h.comp q hiq using 1
  funext z
  rcases z with ⟨(_|(_|i)),hz⟩ <;> rfl

/-- The selected ordinary first companions are independent even when the
selection is infinite. The coefficient field includes all seed derivatives. -/
theorem first_companions_of_linearIndependent {ι : Type*} (r : ι → ℕ)
    (hr : ∀ i, 5 ≤ r i)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (ordinaryCompanion (r i) 1)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  have h := finite_first_companions_of_linearIndependent
    (fun i : t ↦ r i.val) (fun i ↦ hr i.val)
    (hlin.comp (fun i : t ↦ i.val) Subtype.val_injective)
  have hj := h.comp (fun i : t ↦ some (some i))
    ((Option.some_injective _).comp (Option.some_injective _))
  convert hj using 1
  funext i
  change series (ordinaryCompanion (r i.val) 1) = rationalLift (U (r i.val-1) 1)
  rw [rationalLift_apply,U,lift_mk,Nat.sub_add_cancel (by have := hr i.val; omega : 1 ≤ r i.val)]

end
end BinomialPowerSums.Coincident.HarmonicDigits
