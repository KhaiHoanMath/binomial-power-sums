import BinomialPowerSums.OrdinaryCriticalPV
import BinomialPowerSums.SeedDualVariation

/-!
# A nontrivial differential action at a nonsplit place

If the fundamental matrix does not exist over the local field, then a
differential automorphism of a local Picard–Vessiot extension moves one
of its entries. For a cyclic representation the first row suffices.
-/

namespace BinomialPowerSums.SeedGalois

open DifferentialMatrix ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ} {F : Type} [Field F] [Differential F]
  {U : Type} [Field U] [Differential U] [Algebra F U] [DifferentialAlgebra F U]

/-- A full fundamental matrix over the field F. -/
def SplitSystem (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ Y : (Matrix (Fin n) (Fin n) F)ˣ, derivative Y.val = A * Y.val

theorem descend_system (A : Matrix (Fin n) (Fin n) F)
    (Y : (Matrix (Fin n) (Fin n) U)ˣ)
    (hY : derivative Y.val = A.map (algebraMap F U) * Y.val)
    (h : ∀ i j, ∃ a : F, algebraMap F U a = Y.val i j) :
    SplitSystem A := by
  choose z hz using h
  let Z : Matrix (Fin n) (Fin n) F := z
  let f := (algebraMap F U).mapMatrix (m:=Fin n)
  have he : f Z = Y.val := Matrix.ext hz
  have hu : IsUnit Z := by
    have hw := (Matrix.isUnit_iff_isUnit_det _).mp Y.isUnit
    rw [← he, show f Z = _ from (rfl : f Z = (algebraMap F U).mapMatrix Z),
      ← RingHom.map_det,isUnit_iff_ne_zero, map_ne_zero_iff _ (algebraMap F U).injective] at hw
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw)
  refine ⟨hu.unit,?_⟩
  change derivative Z = A * Z
  have hd : f (derivative Z) = derivative Y.val := by
    rw [← he]
    exact (derivative_map (algebraMap F U) (fun a => deriv_algebraMap a) Z).symm
  have hx : f (derivative Z) = f (A * Z) := by rw [hd,hY,map_mul,he]; rfl
  exact Matrix.map_injective (algebraMap F U).injective hx

variable [Algebra ℂ F] [Algebra ℂ U] [IsScalarTower ℂ F U] [CharZero F]

theorem move_entry (A : Matrix (Fin n) (Fin n) F) (hn : ¬ SplitSystem A)
    (Y : (Matrix (Fin n) (Fin n) U)ˣ)
    (hY : derivative Y.val = A.map (algebraMap F U) * Y.val)
    [IsFractionRing (solutionRing (K:=F) Y) U]
    (hc : ∀ a : U, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ U c) :
    ∃ σ : U ≃ₐ[F] U, (∀ a, (σ a)′ = σ a′) ∧ ∃ i j, σ (Y.val i j) ≠ Y.val i j := by
  by_contra! h
  apply hn
  exact descend_system A Y hY <| fun i j =>
    fixed_element_mem_base (C := ℂ) (fun a ha => (hc a).mp ha)
      (fun c => (hc _).mpr ⟨c,rfl⟩) A Y hY _ (fun σ hs => h σ hs i j)

section Cyclic

variable [Algebra K U] [DifferentialAlgebra K U]
    {E : Type} [Field E] [Differential E] [Algebra K E] [Algebra ℂ E]
    (B : Frame n E) (u : ℕ → ℂ) (hm : Least u n)

def seedCoordinates (k : ℕ) : Fin n → K :=
  (SeedGalois.coordinates hm).symm ⟨jet u k, all_mem hm k⟩

theorem seedCoordinates_val (k : ℕ) :
    (SeedGalois.coordinates hm (seedCoordinates u hm k)).val = jet u k := by
  simp [seedCoordinates]

theorem seedCoordinates_fin (i : Fin n) :
    seedCoordinates u hm i.val = Pi.single i 1 := by
  apply (SeedGalois.coordinates hm).injective
  apply Subtype.ext
  rw [seedCoordinates_val,coords_value]
  simp [Pi.single_apply, Algebra.smul_def]

theorem seedCoordinates_deriv (k : ℕ) :
    (connection hm).deriv (seedCoordinates u hm k) = seedCoordinates u hm (k+1) := by
  apply (SeedGalois.coordinates hm).injective
  rw [coords_derivative]
  apply Subtype.ext
  change ambient.deriv (SeedGalois.coordinates hm _).val = _
  rw [seedCoordinates_val,seedCoordinates_val,deriv_jet]

def columnValue (Y : Matrix (Fin n) (Fin n) U) (j : Fin n) : (Fin n → K) →ₗ[K] U where
  toFun v := ∑ i, v i • Y i j
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

omit [Differential U] [Algebra ℂ U] [DifferentialAlgebra K U] in
theorem columnValue_single (Y : Matrix (Fin n) (Fin n) U) (i j : Fin n) :
    columnValue Y j (Pi.single i 1) = Y i j := by simp [columnValue,Pi.single_apply,ite_smul]

omit [Algebra ℂ U] in
theorem columnValue_horizontal (Y : Matrix (Fin n) (Fin n) U)
    (hY : derivative Y = B.system.map (algebraMap K U) * Y) (j : Fin n) :
    B.D.IsSolution (columnValue Y j) := by
  intro x
  have hi (i : Fin n) : (Y i j)′ = columnValue Y j (B.D.deriv (Pi.single i 1)) := by
    simpa only [derivative,Matrix.mul_apply,Frame.system,Matrix.map_apply,columnValue,
      LinearMap.coe_mk,AddHom.coe_mk,Algebra.smul_def] using congrFun (congrFun hY i) j
  conv => lhs; rw [← Finset.univ_sum_single x]
  conv => rhs; rw [← Finset.univ_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (x i) : Fin n → K) = x i • Pi.single i 1 from by
    rw [← Pi.single_smul',smul_eq_mul,mul_one],B.D.leibniz,map_add,map_smul (columnValue Y j),map_smul (columnValue Y j),map_smul (columnValue Y j),
    columnValue_single,Algebra.smul_def,Derivation.leibniz,deriv_algebraMap,hi]
  simp only [smul_eq_mul,Algebra.smul_def]
  ring

omit [Algebra ℂ U] in
theorem scalar_column (hB : B.D = connection hm)
    (Y : Matrix (Fin n) (Fin n) U) (hY : derivative Y = B.system.map (algebraMap K U) * Y)
    (j : Fin n) : ∃ x : U, LocalSolution u n x ∧
      ∀ i : Fin n, Y i j = Differential.deriv^[i.val] x := by
  let φ := columnValue Y j
  have hd : (connection hm).IsSolution φ := hB ▸ columnValue_horizontal B Y hY j
  let x := φ (seedCoordinates u hm 0)
  have he (k : ℕ) : φ (seedCoordinates u hm k) = Differential.deriv^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← seedCoordinates_deriv,← hd,ih,Function.iterate_succ_apply']
  refine ⟨x,?_,fun i => ?_⟩
  · intro P hp
    have hz : (∑ i, P i • seedCoordinates u hm i.val) = 0 := by
      apply (SeedGalois.coordinates hm).injective
      rw [map_sum,map_zero]
      apply Subtype.ext
      change (spanJets u n).subtype (∑ i, _) = 0
      simp only [map_sum,map_smul]
      exact (Finset.sum_congr rfl fun i _ => congrArg (P i • ·)
        (seedCoordinates_val u hm i.val)).trans hp
    have hh := congrArg φ hz
    simp only [map_sum,map_smul,he,map_zero] at hh
    simpa only [Algebra.smul_def] using hh
  · rw [← he,seedCoordinates_fin]; exact (columnValue_single Y i j).symm

end Cyclic

section Local
variable [Algebra K F] [IsScalarTower ℂ K F] [DifferentialAlgebra K F]
    {E : Type} [Field E] [Differential E] [Algebra K E] [Algebra ℂ E]
    [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
    {d : ℕ}

/-- Over a field into which the local Taylor series embed, nonsplitting
and a simple leading zero of any annihilator imply rank-one variation.
The order of this annihilator can exceed the minimal order. -/
theorem Frame.variation_of_nonsplit (B : Frame n E) (u : ℕ → ℂ) (hm : Least u n)
    (hB : B.D = connection hm) (hn : 0 < n)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (hns : ¬ SplitSystem (B.system.map (algebraMap K F)))
    (ι : PowerSeries ℂ →ₐ[ℂ] F)
    (hι : ∀ p : PowerSeries ℂ, ι (PowerSeries.derivative ℂ p) = (ι p)′)
    (P : Fin (d+2) → PowerSeries ℂ)
    (h0 : PowerSeries.constantCoeff (P (Fin.last (d+1))) = 0)
    (h1 : PowerSeries.coeff 1 (P (Fin.last (d+1))) ≠ 0)
    (R : Fin (d+2) → K) (hR : ∀ j, ι (P j) = algebraMap K F (R j))
    (hu : ∑ i,R i • jet u i.val = 0) :
    RankOneVariation B.image := by
  obtain ⟨V, _, _, _, _, _, _, Y, hY, hgen, hcV⟩ := pv_base_change hc B.system B.unit B.equation
  obtain ⟨σ, hσ, i, j, hmove⟩ := move_entry _ hns Y hY hcV
  let : Algebra K V := ((algebraMap F V).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F V := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower ℂ K V := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply ℂ F V, IsScalarTower.algebraMap_apply ℂ K F]; rfl)
  have : DifferentialAlgebra K V := by
    refine ⟨fun a => ?_⟩
    rw [IsScalarTower.algebraMap_apply K F V,deriv_algebraMap,deriv_algebraMap,
      IsScalarTower.algebraMap_apply K F V]
  have hY' : derivative Y.val = B.system.map (algebraMap K V) * Y.val := hY
  obtain ⟨x,hx,hi⟩ := scalar_column B u hm hB Y.val hY' j
  have hmoved : σ x ≠ x := by
    intro he
    have hd (k : ℕ) : σ (Differential.deriv^[k] x) = Differential.deriv^[k] x := by
      induction k with
      | zero => exact he
      | succ k ih => rw [Function.iterate_succ_apply',← hσ,ih]
    exact hmove (by rw [hi,hd])
  let f := IsScalarTower.toAlgHom ℂ F V
  refine SeedDual.simple_variation B u hm hB hn hcV ⟨σ.restrictScalars K,hσ⟩ x hmoved hx
    (f.comp ι) ?_ ?_ P h0 h1 R ?_ hu
  · intro p
    change algebraMap F V (ι _) = (algebraMap F V (ι _))′
    rw [hι,deriv_algebraMap]
  · exact fun p => σ.commutes (ι p)
  · intro j
    change algebraMap F V (ι _) = _
    rw [hR,IsScalarTower.algebraMap_apply K F V]

end Local
end
end BinomialPowerSums.SeedGalois
