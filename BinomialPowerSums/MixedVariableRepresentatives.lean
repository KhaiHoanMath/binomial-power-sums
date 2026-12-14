import BinomialPowerSums.MixedVariableCompanions

/-! # Arbitrary representatives of the mixed selected companion germs

Finite changes to the rational coefficients contribute a polynomial in
the rational base field.  Thus the mixed variable-index independence
theorem concerns the corresponding sequence germs, and is unchanged by
arbitrary finite-prefix modifications at any selected exponent.
-/


namespace BinomialPowerSums.Coincident.MixedVariable
open Filter PowerSeries PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local instance mixedRepresentativeSeedBaseAlgebra : Algebra K (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance mixedRepresentativeSeedBaseTower : IsScalarTower K (field seeds) L :=
  .of_algebraMap_eq (R:=K) (S:=field seeds) (A:=L) fun _ ↦ rfl

/-- Independence over all seed derivatives survives arbitrary finite
changes to every rational sequence, also in infinite families. -/
theorem independent_of_eventuallyEq {ι : Type*} (u v : ι → ℕ → ℚ)
    (hu : AlgebraicIndependent (field seeds) (fun i ↦ series (u i)))
    (huv : ∀ i,u i =ᶠ[atTop] v i) :
    AlgebraicIndependent (field seeds) (fun i ↦ series (v i)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  apply independent_of_mem_adjoin (hu.comp Subtype.val Subtype.val_injective)
  intro i
  obtain ⟨p,hp⟩ := series_sub_of_eventuallyEq (huv i.val)
  let A := Algebra.adjoin (field seeds) (Set.range fun i : s ↦ series (v i.val))
  have hpbase : ((p : K) : L) ∈ field seeds :=
    (field seeds).algebraMap_mem (p : K)
  have hpA : ((p : K) : L) ∈ A :=
    A.algebraMap_mem (⟨_,hpbase⟩ : field seeds)
  have hvA : series (v i.val) ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  have h := A.add_mem hpA hvA
  rw [← hp,sub_add_cancel] at h
  exact h

/-- The actual mixed theorem for arbitrary rational representatives of
the chosen companion germs.  There is one ordinary row at every selected
distinct exponent and at most six distinct signed exponents. -/
theorem at_most_six_representatives {ι : Type*} {n : ℕ} (hn : n ≤ 6)
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (e k : Fin n → ℕ) (he : Function.Injective e)
    (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2)
    (ordinaryRep : ι → ℕ → ℚ) (signedRep : Fin n → ℕ → ℚ)
    (ho : ∀ i,ordinaryCompanion (r i) (j i) =ᶠ[atTop] ordinaryRep i)
    (ha : ∀ i,alternatingCompanion (e i) (k i) =ᶠ[atTop] signedRep i) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (signedRep i)) (fun i ↦ series (ordinaryRep i))) := by
  have h := at_most_six hn r j hr hinj hj e k he hk hke
  let u := Sum.elim (fun i ↦ alternatingCompanion (e i) (k i))
    (fun i ↦ ordinaryCompanion (r i) (j i))
  have hu : AlgebraicIndependent (field seeds) (fun i ↦ series (u i)) := by
    convert h using 1
    funext z
    cases z <;> rfl
  have huv : ∀ i,u i =ᶠ[atTop] Sum.elim signedRep ordinaryRep i := by
    rintro (i|i)
    · exact ha i
    · exact ho i
  have ht := independent_of_eventuallyEq u (Sum.elim signedRep ordinaryRep) hu huv
  convert ht using 1
  funext z
  cases z <;> rfl

/-- All ordinary and signed seed values coexist with the arbitrary
representatives of the selected mixed companion germs over ℂ(z). -/
theorem at_most_six_representatives_with_seeds {ι : Type*} {n : ℕ} (hn : n ≤ 6)
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (e k : Fin n → ℕ) (he : Function.Injective e)
    (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2)
    (ordinaryRep : ι → ℕ → ℚ) (signedRep : Fin n → ℕ → ℚ)
    (ho : ∀ i,ordinaryCompanion (r i) (j i) =ᶠ[atTop] ordinaryRep i)
    (ha : ∀ i,alternatingCompanion (e i) (k i) =ᶠ[atTop] signedRep i) :
    AlgebraicIndependent K
      (Sum.elim (Sum.elim (fun i ↦ series (signedRep i))
        (fun i ↦ series (ordinaryRep i)))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (at_most_six_representatives hn r j hr hinj hj e k he hk hke
      ordinaryRep signedRep ho ha)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.MixedVariable
