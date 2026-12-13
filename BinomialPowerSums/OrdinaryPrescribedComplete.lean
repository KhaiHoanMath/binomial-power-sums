import BinomialPowerSums.CoincidentPrescribedAnalytic
import BinomialPowerSums.CoincidentHigherRecovery
import BinomialPowerSums.MixedPairs
import BinomialPowerSums.CoincidentBoundaryNonextension
import BinomialPowerSums.AlgebraicCofiniteExtension
import BinomialPowerSums.CoincidentMixedCompanions
import BinomialPowerSums.CoincidentOddRank

/-! # Prescribed ordinary companions and mixed extensions

The first namespace isolates arithmetic recovery under the explicit
positive-boundary criterion. `OrdinaryPrescribedComplete` then discharges
that criterion with the proved nonextension theorem and exports all
admissible ordinary exponents at each fixed positive index.

The remaining namespaces retain the cubic and quartic references during
mixed recovery. Every prescribed ordinary family can therefore coexist
with an infinite selected alternating family at an independently fixed
positive index, over the field of every derivative of every seed.
-/
namespace BinomialPowerSums.Coincident.OrdinaryPrescribed
open PowerSeries Companions CompanionJets PrimeJet SharedPrime HarmonicDigits HarmonicRank
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem invariant_independent (hboundary : ∀ r, 5 ≤ r → BoundaryNonextension r) :
    LinearIndependent ℚ (fun n : ℕ ↦ affineHarmonic (n+5)) := by
  exact (prescribed_affine_independent_of_boundary hboundary).comp
    (fun n ↦ (⟨n+5,by omega⟩ : {r : ℕ // 5 ≤ r}))
    (by
      intro i j hij
      have he := congrArg Subtype.val hij
      change i+5=j+5 at he
      omega)

theorem reference_family_independent (hboundary : ∀ r, 5 ≤ r → BoundaryNonextension r) :
    AlgebraicIndependent (field seeds) (firstCompanionFamily (fun n : ℕ ↦ n+5)) :=
  full_first_family_of_linearIndependent (fun n ↦ n+5) (by intro n; omega)
    (invariant_independent hboundary)

def firstIndex : ℕ → Option (Option ℕ)
  | 0 => none
  | 1 => some none
  | n+2 => some (some n)

private def firstDecode : Option (Option ℕ) → ℕ :=
  fun o ↦ o.elim 0 (fun o ↦ o.elim 1 (fun n ↦ n+2))

private theorem firstDecode_firstIndex (n : ℕ) : firstDecode (firstIndex n)=n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem firstIndex_injective : Function.Injective firstIndex := by
  intro i j hij
  simpa only [firstDecode_firstIndex] using congrArg firstDecode hij

theorem firstIndex_value (n : ℕ) :
    firstCompanionFamily (fun k : ℕ ↦ k+5) (firstIndex n)=
      series (ordinaryCompanion (n+3) 1) := by
  cases n with
  | zero => exact lift_mk _
  | succ n =>
    cases n with
    | zero => exact lift_mk _
    | succ n =>
      change rationalLift (U (n+5-1) 1)=series (ordinaryCompanion (n+1+1+3) 1)
      rw [rationalLift_apply,U,lift_mk,Nat.sub_add_cancel (by omega : 1 ≤ n+5)]

/-- Every ordinary first companion, for every exponent at least three,
is in one algebraically independent family over all seed derivatives. -/
theorem all_first_companions (hboundary : ∀ r, 5 ≤ r → BoundaryNonextension r) :
    AlgebraicIndependent (field seeds)
      (fun n : ℕ ↦ series (ordinaryCompanion (n+3) 1)) := by
  have h := (reference_family_independent hboundary).comp firstIndex firstIndex_injective
  convert h using 1
  funext n
  exact (firstIndex_value n).symm

/-- At any positive fixed index, every admissible ordinary exponent is
included. The explicit sequence starts at the smallest allowed exponent. -/
theorem all_at_fixed_index (hboundary : ∀ r, 5 ≤ r → BoundaryNonextension r)
    (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (field seeds)
      (fun n : ℕ ↦ series (ordinaryCompanion (n+2*j+1) j)) := by
  by_cases hj1 : j=1
  · subst j
    simpa only [Nat.mul_one,Nat.add_assoc] using all_first_companions hboundary
  · have hlin : LinearIndependent ℚ (fun n : ℕ ↦ affineHarmonic (n+2*j+1)) :=
      (prescribed_affine_independent_of_boundary hboundary).comp
        (fun n ↦ (⟨n+2*j+1,by omega⟩ : {r : ℕ // 5 ≤ r}))
        (by
          intro a b hab
          have he := congrArg Subtype.val hab
          change a+2*j+1=b+2*j+1 at he
          omega)
    exact HigherIndex.companions_of_linearIndependent j (by omega)
      (fun n ↦ n+2*j+1) (by intro n; omega) hlin

/-- Any prescribed distinct exponents in the recurrence range, finite
or infinite, may be used at the fixed positive companion index. -/
theorem prescribed_companions (hboundary : ∀ r, 5 ≤ r → BoundaryNonextension r)
    {ι : Type*} (j : ℕ) (hj : 0 < j)
    (e : ι → ℕ) (hinj : Function.Injective e)
    (he : ∀ i, j < (e i+1)/2) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (ordinaryCompanion (e i) j)) := by
  let k : ι → ℕ := fun i ↦ e i-(2*j+1)
  have hk (i : ι) : k i+2*j+1=e i := by have := he i; dsimp [k]; omega
  have hki : Function.Injective k := by
    intro i l h
    apply hinj
    rw [← hk i,← hk l,h]
  have h := (all_at_fixed_index hboundary j hj).comp k hki
  convert h using 1
  funext i
  change series (ordinaryCompanion (e i) j)=
    series (ordinaryCompanion (k i+2*j+1) j)
  rw [hk i]

/-- All seed values of both families coexist with any prescribed
ordinary collection at one positive index. -/
theorem prescribed_companions_and_all_seeds
    (hboundary : ∀ r, 5 ≤ r → BoundaryNonextension r)
    {ι : Type*} (j : ℕ) (hj : 0 < j)
    (e : ι → ℕ) (hinj : Function.Injective e)
    (he : ∀ i, j < (e i+1)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun i ↦ series (ordinaryCompanion (e i) j))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower
    (S := field seeds) _ (prescribed_companions hboundary j hj e hinj he)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.OrdinaryPrescribed

/-! # Prescribed ordinary companions at every fixed positive index

The boundary obstruction is proved for the actual harmonic numerator and
ordinary seed. Combining it with formal denominator clearing and the
prime-jet recovery gives every admissible ordinary exponent at any one
fixed positive companion index. No selection of these exponents remains.

The last two results allow an arbitrary finite set of Laurent series to
have been adjoined first. In particular, any finite independent family
of companions at different indices has cofinally many ordinary extensions.
-/
namespace BinomialPowerSums.Coincident.OrdinaryPrescribedComplete
open Filter PowerSeries Companions CompanionJets PrimeJet HarmonicDigits HarmonicRank
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem boundary_nonextension (r : ℕ) (hr : 5 ≤ r) : BoundaryNonextension r :=
  no_analytic_boundary_factor r hr

/-- All affine harmonic corrections for distinct exponents at least five
are rationally linearly independent. -/
theorem affine_independent :
    LinearIndependent ℚ (fun r : {r : ℕ // 5 ≤ r} ↦ affineHarmonic r.val) :=
  prescribed_affine_independent_of_boundary boundary_nonextension

/-- Every ordinary first companion, including the cubic and quartic
ones, belongs to the same independent family over all seed derivatives. -/
theorem all_first_companions :
    AlgebraicIndependent (field seeds)
      (fun n : ℕ ↦ series (ordinaryCompanion (n+3) 1)) :=
  OrdinaryPrescribed.all_first_companions boundary_nonextension

/-- All admissible ordinary exponents at any fixed positive index. -/
theorem all_at_fixed_index (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (field seeds)
      (fun n : ℕ ↦ series (ordinaryCompanion (n+2*j+1) j)) :=
  OrdinaryPrescribed.all_at_fixed_index boundary_nonextension j hj

/-- A prescribed finite or infinite family of distinct exponents. -/
theorem prescribed_companions {ι : Type*} (j : ℕ) (hj : 0 < j)
    (e : ι → ℕ) (hinj : Function.Injective e)
    (he : ∀ i, j < (e i+1)/2) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (ordinaryCompanion (e i) j)) :=
  OrdinaryPrescribed.prescribed_companions boundary_nonextension j hj e hinj he

/-- The prescribed ordinary collection coexists with all ordinary and
alternating seed values over the rational-function field. -/
theorem prescribed_companions_and_all_seeds {ι : Type*} (j : ℕ) (hj : 0 < j)
    (e : ι → ℕ) (hinj : Function.Injective e)
    (he : ∀ i, j < (e i+1)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun i ↦ series (ordinaryCompanion (e i) j))
        (fun f : Label ↦ series (f.companion f.seedIndex))) :=
  OrdinaryPrescribed.prescribed_companions_and_all_seeds
    boundary_nonextension j hj e hinj he

/-- Adjoining finitely many arbitrary Laurent series leaves every
sufficiently large ordinary exponent transcendental at a fixed index. -/
theorem eventually_transcendental_over_finite (j : ℕ) (hj : 0 < j)
    (s : Set (LaurentSeries ℂ)) (hs : s.Finite) :
    ∀ᶠ r in atTop, j < (r+1)/2 ∧
      Transcendental (IntermediateField.adjoin (field seeds) s)
        (series (ordinaryCompanion r j)) := by
  have h := AlgebraicSelection.eventually_transcendental_field_finite
    (fun n : ℕ ↦ series (ordinaryCompanion (n+2*j+1) j))
    (all_at_fixed_index j hj) s hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+2*j+1)] with r hr
  have hNr : N ≤ r-(2*j+1) := by omega
  have he : r-(2*j+1)+2*j+1=r := by omega
  exact ⟨by omega,by simpa only [he] using hN _ hNr⟩

/-- Any already independent finite collection, possibly involving
different indices or both signs, extends by every sufficiently large
ordinary exponent at the requested positive index. -/
theorem eventually_independent_extension {ι : Type*} [Finite ι]
    (j : ℕ) (hj : 0 < j) (g : ι → LaurentSeries ℂ)
    (hg : AlgebraicIndependent (field seeds) g) :
    ∀ᶠ r in atTop, j < (r+1)/2 ∧
      AlgebraicIndependent (field seeds)
        (fun o : Option ι ↦ o.elim (series (ordinaryCompanion r j)) g) := by
  have h := AlgebraicSelection.eventually_independent_option
    (fun n : ℕ ↦ series (ordinaryCompanion (n+2*j+1) j))
    (all_at_fixed_index j hj) g hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+2*j+1)] with r hr
  have hNr : N ≤ r-(2*j+1) := by omega
  have he : r-(2*j+1)+2*j+1=r := by omega
  exact ⟨by omega,by simpa only [he] using hN _ hNr⟩

end
end BinomialPowerSums.Coincident.OrdinaryPrescribedComplete

/-! # Retaining the ordinary reference companions in mixed recovery

The cubic and quartic reference rows remain independent after adjoining
the selected signed invariants. Keeping those two rows during finite
recovery gives an infinite mixed family that includes both references.
-/
namespace BinomialPowerSums.Coincident.MixedReferenceRecovery
open PowerSeries Filter PrimeJet SharedPrime CompanionJets Companions HarmonicDigits
open HigherIndex SignedHarmonicDigits SeedInvariantScalars
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := LaurentSeries ℂ) fun _ ↦ rfl

private theorem supported_raise {f : LaurentSeries ℂ} (hf : Supported id 0 f) (k : ℕ) :
    Supported id k f := by
  obtain ⟨v,hv,rfl⟩ := hf
  refine ⟨v,?_,rfl⟩
  intro d
  filter_upwards [hv d] with p h hp hd n hn
  have he := h hp hd n hn
  unfold allowance at he ⊢
  split_ifs at he ⊢ <;> omega

private theorem signed_generators_supported {κ : Type*} (t : κ → ℕ) (k : ℕ) :
    ∀ y ∈ MixedOrdinary.generators t, Supported id k y := by
  rintro y (hy | ⟨i,rfl⟩)
  · exact seeds_uniform id k y hy
  · apply supported_raise _ k
    apply CrossConstants.odd_supported_full (half_affine_law (t i))
    simpa only [coeff_zero_eq_constantCoeff_apply] using half_affine_zero (t i)

/-- Infinite recovery over the signed-invariant field keeps both
ordinary reference rows, as well as every prescribed larger row. -/
theorem full_family_over_invariants {ι κ : Type*} (r : ι → ℕ) (t : κ → ℕ)
    (j : ℕ) (hj : 0 < j) (hr : ∀ i,5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i)))
    (htlin : LinearIndependent ℚ (fun i ↦ halfAffine (t i))) :
    AlgebraicIndependent (field (MixedOrdinary.generators t)) (originalFamily j r) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let u : Set ι := (fun i ↦ some (some i)) ⁻¹' s
  have hu : u.Finite := Set.Finite.preimage
    (((Option.some_injective _).comp (Option.some_injective _)).injOn) hs
  let : Fintype u := hu.fintype
  let q : s → Option (Option u)
    | ⟨none,_⟩ => none
    | ⟨some none,_⟩ => some none
    | ⟨some (some i),hi⟩ => some (some ⟨i,hi⟩)
  have hq (z : s) : Option.map (Option.map Subtype.val) (q z)=z.val := by
    rcases z with ⟨(_|(_|i)),hz⟩ <;> rfl
  have hiq : Function.Injective q := by
    intro z w he
    apply Subtype.ext
    rw [← hq z,← hq w,he]
  have h := finite_original_independent_over (S := MixedOrdinary.generators t)
    j hj (fun i : u ↦ r i.val)
    (fun i ↦ hr i.val)
    (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
    (signed_generators_supported t (2*j-1))
    (MixedOrdinary.coordinates_over_invariants (fun i : u ↦ r i.val) t j hj
      (fun i ↦ hr i.val) (hrlin.comp Subtype.val Subtype.val_injective) htlin)
  convert h.comp q hiq using 1
  funext z
  rcases z with ⟨(_|(_|i)),hz⟩ <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem full_family_joint_invariants {ι κ : Type*} (r : ι → ℕ) (t : κ → ℕ)
    (j : ℕ) (hj : 0 < j) (hr : ∀ i,5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i)))
    (htlin : LinearIndependent ℚ (fun i ↦ halfAffine (t i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (originalFamily j r) (fun i ↦ rationalLift (halfAffine (t i)))) := by
  have h : AlgebraicIndependent (extendedField (MixedOrdinary.invariants t))
      (originalFamily j r) := by
    exact Eq.mpr (congrArg
      (fun F : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ) ↦
        AlgebraicIndependent F (originalFamily j r))
      (union_field (MixedOrdinary.invariants t)))
        (full_family_over_invariants r t j hj hr hrlin htlin)
  apply AlgebraicIndependent.sumElim_iff.mpr
  refine ⟨half_affine_independent t htlin,?_⟩
  change AlgebraicIndependent
    (IntermediateField.adjoin (field seeds)
      (Set.range fun i ↦ rationalLift (halfAffine (t i)))) _ at h
  exact h.restrictScalars (IsFractionRing.injective
    (Algebra.adjoin (field seeds) (Set.range fun i ↦ rationalLift (halfAffine (t i))))
    (IntermediateField.adjoin (field seeds) (Set.range fun i ↦ rationalLift (halfAffine (t i)))))

private def rows {ι : Type*} (j : ℕ) (r : ι → ℕ) : Option (Option ι) → ℚ⟦X⟧ :=
  fun o ↦ o.elim (U 2 j) (fun o ↦ o.elim (U 3 j) (fun i ↦ U (r i-1) j))

private theorem lift_rows {ι : Type*} (j : ℕ) (r : ι → ℕ) (o : Option (Option ι)) :
    rationalLift (rows j r o)=originalFamily j r o := by
  rcases o with (_|(_|i)) <;> rfl

/-- Ordinary reference rows, all chosen ordinary rows, and all chosen
alternating rows are jointly independent over every seed derivative. -/
theorem joint_with_references {ι κ : Type*} (r : ι → ℕ) (s : κ → ℕ)
    (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (hr : ∀ i,5 ≤ r i)
    (hs : ∀ i,2 ≤ s i) (hks : ∀ i,k < (s i+1)/2)
    (hrlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i)))
    (hslin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (originalFamily j r)
        (fun i ↦ series (alternatingCompanion (s i+1) k))) := by
  have h := full_family_joint_invariants r s j hj hr hrlin hslin
  let v := rows j r
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfAffine (s i)))
        (fun i ↦ rationalLift (v i))) := by
    convert h.comp (Equiv.sumComm κ (Option (Option ι)))
      (Equiv.sumComm κ (Option (Option ι))).injective using 1
    funext z
    cases z with
    | inl i => rfl
    | inr i => exact lift_rows j r i
  have hb := SeedInvariantScalars.independent_of_joint v hswap
  have hconst (o) : HalfBlocks.First (v o) 0 := by
    rcases o with (_|(_|i))
    · exact CrossConstants.ordinary_half_constant 2 j
    · exact CrossConstants.ordinary_half_constant 3 j
    · exact CrossConstants.ordinary_half_constant (r i-1) j
  have hsupp (o) : Supported HalfBlocks.m 0 (rationalLift (v o)) := by
    rcases o with (_|(_|i))
    · exact CrossConstants.ordinary_supported_half 2 j
    · exact CrossConstants.ordinary_supported_half 3 j
    · exact CrossConstants.ordinary_supported_half (r i-1) j
  have hAlt := SignedHarmonicDigits.relative_companions v hconst hsupp k hk s hs hks hb
  have hOrd : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (v i)) := by
    convert h.comp Sum.inl Sum.inl_injective using 1
    funext i
    exact lift_rows j r i
  have hm : Set.range (fun i ↦ rationalLift (v i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField v) (LaurentSeries ℂ)) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem v i⟩,rfl⟩
  have hsum := hOrd.sumElim_of_tower (S := SeedInvariantScalars.extendedField v) hm hAlt
  convert hsum.comp (Equiv.sumComm (Option (Option ι)) κ)
    (Equiv.sumComm (Option (Option ι)) κ).injective using 1
  funext z
  cases z with
  | inl i => exact (lift_rows j r i).symm
  | inr i => exact (MixedCompanions.lift_signedRow (s i) k).symm

end
end BinomialPowerSums.Coincident.MixedReferenceRecovery

/-! # Prescribed ordinary exponents with selected alternating exponents

At independently fixed positive indices, every prescribed admissible
ordinary exponent can coexist with an infinite increasing selection of
alternating exponents. The first-index result retains the cubic and
quartic ordinary companions as well as every larger exponent.
-/
namespace BinomialPowerSums.Coincident.MixedPrescribed
open PowerSeries Filter Companions CompanionJets PrimeJet HarmonicDigits SignedHarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem exists_odd_tail (k : ℕ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i,4 ≤ s i) ∧
      (∀ i,k < (s i+1)/2) ∧ LinearIndependent ℚ (fun i ↦ halfAffine (s i)) := by
  obtain ⟨e,he,hr,hlin⟩ := OddHarmonicRank.exists_independent_affine
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop he.nat_tendsto_atTop
  let a := e ∘ φ
  have ha : StrictMono a := hm
  have hab (i : ℕ) : i+4 ≤ a i := by
    induction i with
    | zero => exact hr (φ 0)
    | succ i ih =>
      have h := ha (Nat.lt_succ_self i)
      simp only [Nat.succ_eq_add_one] at h ⊢
      omega
  refine ⟨fun i ↦ a (i+2*k),fun _ _ h ↦ ha (Nat.add_lt_add_right h _),
    fun i ↦ hr (φ (i+2*k)),fun i ↦ ?_,?_⟩
  · have h := hab (i+2*k)
    change k < (a (i+2*k)+1)/2
    omega
  · exact (hlin.comp φ hφ.injective).comp (fun i ↦ i+2*k)
      (fun _ _ h ↦ Nat.add_right_cancel h)

/-- The ordinary exponents are arbitrary and prescribed. Only the
alternating exponents are selected, and both positive indices are free. -/
theorem prescribed_ordinary_selected_alternating {ι : Type*}
    (r : ι → ℕ) (hinj : Function.Injective r) (hr : ∀ i,5 ≤ r i)
    (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i,5 ≤ t i ∧ k < t i/2) ∧
      AlgebraicIndependent (field seeds)
        (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) j))
          (fun i ↦ series (alternatingCompanion (t i) k))) := by
  obtain ⟨s,hs,h4,hks,hlin⟩ := exists_odd_tail k
  refine ⟨fun i ↦ s i+1,fun _ _ h ↦ Nat.add_lt_add_right (hs h) 1,?_,?_⟩
  · intro i
    exact ⟨by change 5 ≤ s i+1; have := h4 i; omega,hks i⟩
  · apply MixedCompanions.joint_of_linearIndependent r s j k hj hk hr
      (fun i ↦ (by decide : 2 ≤ 4).trans (h4 i)) hks _ hlin
    exact OrdinaryPrescribedComplete.affine_independent.comp
      (fun i ↦ (⟨r i,hr i⟩ : {r : ℕ // 5 ≤ r}))
      (by intro a b hab; apply hinj; exact congrArg Subtype.val hab)

/-- At any positive ordinary index, the prescribed ordinary family
may contain every admissible exponent. -/
theorem all_ordinary_selected_alternating (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i,5 ≤ t i ∧ k < t i/2) ∧
      AlgebraicIndependent (field seeds)
        (Sum.elim (fun n : ℕ ↦ series (ordinaryCompanion (n+2*j+1) j))
          (fun i ↦ series (alternatingCompanion (t i) k))) := by
  by_cases hj1 : j=1
  · subst j
    obtain ⟨s,hs,h4,hks,hlin⟩ := exists_odd_tail k
    have h := MixedReferenceRecovery.joint_with_references (fun n : ℕ ↦ n+5) s 1 k
      (by decide) hk (by intro n; omega) (fun i ↦ (by decide : 2 ≤ 4).trans (h4 i))
      hks (OrdinaryPrescribed.invariant_independent
        OrdinaryPrescribedComplete.boundary_nonextension) hlin
    refine ⟨fun i ↦ s i+1,fun _ _ h ↦ Nat.add_lt_add_right (hs h) 1,?_,?_⟩
    · intro i
      exact ⟨by change 5 ≤ s i+1; have := h4 i; omega,hks i⟩
    · convert h.comp (Sum.map OrdinaryPrescribed.firstIndex id)
        (Sum.map_injective.mpr ⟨OrdinaryPrescribed.firstIndex_injective,
          Function.injective_id⟩) using 1
      funext z
      cases z with
      | inl n => exact (OrdinaryPrescribed.firstIndex_value n).symm
      | inr i => rfl
  · exact prescribed_ordinary_selected_alternating (fun n ↦ n+2*j+1)
      (by intro a b hab; change a+2*j+1=b+2*j+1 at hab; omega)
      (by intro n; omega) j k hj hk

/-- An arbitrary prescribed finite or infinite ordinary family in the
recurrence range coexists with an infinite alternating selection. -/
theorem admissible_prescribed_ordinary_selected_alternating {ι : Type*}
    (r : ι → ℕ) (hinj : Function.Injective r) (j k : ℕ)
    (hj : 0 < j) (hk : 0 < k) (hr : ∀ i,j < (r i+1)/2) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i,5 ≤ t i ∧ k < t i/2) ∧
      AlgebraicIndependent (field seeds)
        (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) j))
          (fun i ↦ series (alternatingCompanion (t i) k))) := by
  obtain ⟨t,ht,htb,h⟩ := all_ordinary_selected_alternating j k hj hk
  let q : ι → ℕ := fun i ↦ r i-(2*j+1)
  have hq (i : ι) : q i+2*j+1=r i := by have := hr i; dsimp [q]; omega
  have hqi : Function.Injective q := by
    intro i l he
    apply hinj
    rw [← hq i,← hq l,he]
  refine ⟨t,ht,htb,?_⟩
  convert h.comp (Sum.map q id)
    (Sum.map_injective.mpr ⟨hqi,Function.injective_id⟩) using 1
  funext z
  cases z with
  | inl i =>
    change series (ordinaryCompanion (r i) j)=
      series (ordinaryCompanion (q i+2*j+1) j)
    rw [hq i]
  | inr i => rfl

/-- The mixed family also coexists with all seed values over the
original rational-function field. -/
theorem prescribed_ordinary_selected_alternating_with_seeds {ι : Type*}
    (r : ι → ℕ) (hinj : Function.Injective r) (hr : ∀ i,5 ≤ r i)
    (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i,5 ≤ t i ∧ k < t i/2) ∧
      AlgebraicIndependent (RatFunc ℂ)
        (Sum.elim
          (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) j))
            (fun i ↦ series (alternatingCompanion (t i) k)))
          (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨t,ht,htb,h⟩ := prescribed_ordinary_selected_alternating r hinj hr j k hj hk
  refine ⟨t,ht,htb,?_⟩
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _ h
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

/-- The fully admissible prescribed ordinary family and the selected
alternating family coexist with every seed value of either sign. -/
theorem admissible_prescribed_ordinary_selected_alternating_with_seeds {ι : Type*}
    (r : ι → ℕ) (hinj : Function.Injective r) (j k : ℕ)
    (hj : 0 < j) (hk : 0 < k) (hr : ∀ i,j < (r i+1)/2) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i,5 ≤ t i ∧ k < t i/2) ∧
      AlgebraicIndependent (RatFunc ℂ)
        (Sum.elim
          (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) j))
            (fun i ↦ series (alternatingCompanion (t i) k)))
          (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨t,ht,htb,h⟩ :=
    admissible_prescribed_ordinary_selected_alternating r hinj j k hj hk hr
  refine ⟨t,ht,htb,?_⟩
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _ h
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.MixedPrescribed

/-! # A prescribed mixed tower with every ordinary first companion

All ordinary first companions coexist with all seed values, one prescribed
alternating first companion, and two prescribed companions of each sign
at every higher index. The tail exponents are arbitrary subject only to
distinctness within each pair and the stated recurrence ranges.
-/

namespace BinomialPowerSums.Coincident.OrdinaryPrescribedTower
open CompanionJets PrimeJet PrimeJet.SharedPrime Companions
open scoped LaurentSeries RatFunc
noncomputable section

abbrev K := RatFunc ℂ
abbrev L := LaurentSeries ℂ

def ordinaryRows (n : ℕ) : L := series (ordinaryCompanion (n+3) 1)

def initial : ℕ ⊕ Label → L :=
  Sum.elim ordinaryRows (fun f ↦ series (f.companion f.seedIndex))

theorem initial_independent : AlgebraicIndependent K initial := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _
    OrdinaryPrescribedComplete.all_first_companions
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

theorem initial_lower (i : ℕ ⊕ Label) : initial i ∈ seeds ∪ lower 2 := by
  cases i with
  | inl n => exact .inr ⟨n+2,1,0,by decide,rfl⟩
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

theorem initial_below (i : ℕ ⊕ Label) : initial i ∈ MixedPairs.below 1 := by
  cases i with
  | inl n =>
    let k : Fin (Label.ordinary n).width := ⟨1,by simp only [Label.width]; omega⟩
    exact .inr ⟨_,k,_,companion_row _ _,
      Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),0,rfl⟩
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

/-- Every ordinary first companion, one alternating first companion,
all seeds, and two companions of each sign at every higher index are
jointly algebraically independent. Every exponent in the statement is
prescribed; none is chosen by the theorem. -/
theorem with_all_seeds (a : ℕ) (P Q S T : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (hu : ∀ i,i+2 < (P i+4)/2) (hST : ∀ i,S i < T i)
    (hw : ∀ i,i+2 < (S i+4)/2) :
    AlgebraicIndependent K (MixedPairs.combined initial 1 a P Q S T) := by
  apply MixedPairs.combine 1 a P Q S T hpq (by simpa [Nat.add_assoc] using hu) hST hw
    initial_independent initial_lower initial_below

end
end BinomialPowerSums.Coincident.OrdinaryPrescribedTower
