import BinomialPowerSums.FifthDerivativeTranscendenceBasis

/-!
# Fifth-power derivative bases after a coefficient-field extension

Once the initial quartet is independent over an intermediate field, the
proved differential equation gives the complete relative field, every
shifted quartet, and the exact relative transcendence degree. The input is
explicitly relative independence; concrete applications must prove it.
-/

namespace BinomialPowerSums.FifthComplex.RelativeBasis

open CompanionJets
open scoped PowerSeries LaurentSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000

local instance relativeBasisLaurentAlgebra : Algebra K L := RatFunc.liftAlgebra ℂ L

variable (E : IntermediateField K L)

local instance coefficientBaseAlgebra : Algebra K E := E.toSubalgebra.algebra

local instance coefficientBaseSMul : SMul K E := (coefficientBaseAlgebra E).toSMul

local instance coefficientBaseModule : _root_.Module K E :=
  @Algebra.toModule K E _ _ (coefficientBaseAlgebra E)

local instance coefficientLaurentAlgebra : Algebra E L := E.toAlgebra

local instance coefficientLaurentSMul : SMul E L := (coefficientLaurentAlgebra E).toSMul

local instance coefficientLaurentModule : _root_.Module E L :=
  @Algebra.toModule E L _ _ (coefficientLaurentAlgebra E)

local instance coefficientLaurentTower : IsScalarTower K E L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Adjoin every derivative of the fifth-power seed to the chosen field. -/
def field : IntermediateField E L := IntermediateField.adjoin E (Set.range complexJet)

local instance relativeFieldAlgebra : Algebra E (field E) :=
  (field E).toSubalgebra.algebra

local instance relativeFieldModule : _root_.Module E (field E) :=
  @Algebra.toModule E (field E) _ _ (relativeFieldAlgebra E)

local instance relativeFieldFaithful : FaithfulSMul E (field E) :=
  (faithfulSMul_iff_algebraMap_injective E (field E)).mpr
    (algebraMap E (field E)).injective

local instance totalFieldAlgebra : Algebra K (field E) :=
  ((algebraMap E (field E)).comp (algebraMap K E)).toAlgebra

local instance totalFieldSMul : SMul K (field E) := (totalFieldAlgebra E).toSMul

local instance totalFieldModule : _root_.Module K (field E) :=
  @Algebra.toModule K (field E) _ _ (totalFieldAlgebra E)

local instance totalFieldTower : IsScalarTower K E (field E) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Four consecutive seed derivatives inside the relative derivative field. -/
def quartet (k : ℕ) (i : Fin 4) : field E :=
  ⟨complexJet (k+i.val),IntermediateField.subset_adjoin E _ ⟨k+i.val,rfl⟩⟩

theorem four_consecutive_generate (k : ℕ) :
    IntermediateField.adjoin E (Set.range fun i : Fin 4 => complexJet (k+i.val)) = field E := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin E _ ⟨k+i.val,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    have hm : complexJet n ∈ IntermediateField.adjoin K
        (Set.range fun i : Fin 4 => complexJet (k+i.val)) := by
      rw [FifthComplex.four_consecutive_generate]
      exact IntermediateField.subset_adjoin K _ ⟨n,rfl⟩
    have hle : IntermediateField.adjoin K
        (Set.range fun i : Fin 4 => complexJet (k+i.val)) ≤
        (IntermediateField.adjoin E
          (Set.range fun i : Fin 4 => complexJet (k+i.val))).restrictScalars K := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact IntermediateField.subset_adjoin E _ ⟨i,rfl⟩
    exact hle hm

theorem quartet_generates (k : ℕ) :
    IntermediateField.adjoin E (Set.range (quartet E k)) = ⊤ := by
  apply IntermediateField.lift_injective (field E)
  rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top]
  exact four_consecutive_generate E k

/-- Generators of the coefficient field together with a shifted quartet
generate the joint field over the original rational-function field. -/
theorem joint_generates {ι : Type*} (b : ι → E)
    (hb : IntermediateField.adjoin K (Set.range b) = ⊤) (k : ℕ) :
    IntermediateField.adjoin K
      (Set.range (Sum.elim (quartet E k) (algebraMap E (field E) ∘ b))) = ⊤ := by
  let H : IntermediateField K (field E) := IntermediateField.adjoin K
    (Set.range (Sum.elim (quartet E k) (algebraMap E (field E) ∘ b)))
  have hbase (a : E) : algebraMap E (field E) a ∈ H := by
    have ha : a ∈ IntermediateField.adjoin K (Set.range b) := by
      rw [hb]
      exact IntermediateField.mem_top
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact IntermediateField.subset_adjoin K _ ⟨Sum.inr i,rfl⟩
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply K E (field E)]
      exact H.algebraMap_mem a
    | add x y _ _ hx hy => rw [map_add]; exact H.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact H.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact H.inv_mem hx
  apply top_le_iff.mp
  intro x _
  have hx : x ∈ IntermediateField.adjoin E (Set.range (quartet E k)) := by
    rw [quartet_generates]
    exact IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact IntermediateField.subset_adjoin K _ ⟨Sum.inl i,rfl⟩
  | algebraMap a => exact hbase a
  | add x y _ _ hx hy => exact H.add_mem hx hy
  | mul x y _ _ hx hy => exact H.mul_mem hx hy
  | inv x _ hx => exact H.inv_mem hx

private theorem quartet_algebraic (k : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin E (Set.range (quartet E k))) (field E) := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin E (Set.range (quartet E k)) := by
    rw [quartet_generates]
    exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (A := field E)
    (⟨x,hx⟩ : IntermediateField.adjoin E (Set.range (quartet E k)))

variable (hi : AlgebraicIndependent E (fun i : Fin 4 => complexJet i.val))

include hi

theorem initial_basis : IsTranscendenceBasis E (quartet E 0) := by
  have h : AlgebraicIndependent E (quartet E 0) := by
    apply AlgebraicIndependent.of_comp (field E).val
    change AlgebraicIndependent E (fun i : Fin 4 => complexJet (0+i.val))
    simpa only [Nat.zero_add] using hi
  exact h.isTranscendenceBasis_iff_isAlgebraic.mpr (quartet_algebraic E 0)

/-- Exact relative transcendence degree of the full seed derivative field. -/
theorem trdeg : Algebra.trdeg E (field E) = 4 := by
  simpa using (initial_basis E hi).cardinalMk_eq_trdeg.symm

theorem shifted_basis (k : ℕ) : IsTranscendenceBasis E (quartet E k) := by
  let := quartet_algebraic E k
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E (quartet E k)
  simp [trdeg E hi]

theorem shifted_independent (k : ℕ) :
    AlgebraicIndependent E (fun i : Fin 4 => complexJet (k+i.val)) :=
  (shifted_basis E hi k).1.map' (f := (field E).val) (field E).val.injective

/-- A basis of the coefficient field followed by any shifted quartet is
a basis of the complete joint derivative field. -/
theorem joint_basis {ι : Type*} (b : ι → E) (hb : IsTranscendenceBasis K b) (k : ℕ) :
    IsTranscendenceBasis K
      (Sum.elim (quartet E k) (algebraMap E (field E) ∘ b)) :=
  hb.sumElim_comp (shifted_basis E hi k)

/-- Exact addition of the relative degree to any known coefficient-field degree. -/
theorem total_trdeg (n : Cardinal) (hn : Algebra.trdeg K E = n) :
    Algebra.trdeg K (field E) = n + 4 := by
  have h := (_root_.trdeg_add_eq K E (A := field E)).symm
  rw [hn,trdeg E hi] at h
  exact h

end
end BinomialPowerSums.FifthComplex.RelativeBasis
