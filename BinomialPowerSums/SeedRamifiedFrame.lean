import BinomialPowerSums.SeedRamifiedLaurent

/-! # Contracting a Laurent lattice through a ramified frame

A frame records coordinates after `z = t^e` and an injective change of
coordinates over the Laurent field. The coordinate matrix may be
rectangular. A left inverse is needed over the field, with no integrality
condition. Every contracted `t^k` lattice is bounded and absorbs all
vectors after multiplication by a power of `z`.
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

variable {e n d : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]

/-- A Laurent frame with full column rank, after pullback by `z = t^e`. -/
structure Frame (he : 0 < e) (n d : ℕ) (V : Type) [AddCommGroup V] [Module QK V] where
  basis : Module.Basis (Fin n) QK V
  matrix : Matrix (Fin d) (Fin n) L
  inverse : Matrix (Fin n) (Fin d) L
  left : inverse * matrix = 1

namespace Frame

variable (F : Frame he n d V)

/-- Coordinates in the pullback frame. -/
def coord : V →+ (Fin d → L) where
  toFun v := F.matrix.mulVec (fun i => pull he (baseMap (F.basis.repr v i)))
  map_zero' := by simp; exact Matrix.mulVec_zero _
  map_add' := by
    intro u v
    simp only [map_add,Finsupp.add_apply]
    exact Matrix.mulVec_add _ _ _

theorem coord_smul (a : QK) (v : V) :
    F.coord (a • v) = pull he (baseMap a) • F.coord v := by
  change F.matrix.mulVec _ = _ • F.matrix.mulVec _
  rw [← Matrix.mulVec_smul]
  congr 1
  ext i
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,Pi.smul_apply]

theorem coord_recover (v : V) :
    F.inverse.mulVec (F.coord v) = fun i => pull he (baseMap (F.basis.repr v i)) := by
  change F.inverse.mulVec (F.matrix.mulVec _) = _
  rw [Matrix.mulVec_mulVec,F.left,Matrix.one_mulVec]

theorem coord_pow_coeff (v : V) (k : ℕ) (i : Fin d) (m : ℤ) :
    (F.coord (z^k • v) i).coeff m = (F.coord v i).coeff (m - k * (e : ℤ)) := by
  rw [coord_smul,Pi.smul_apply,smul_eq_mul,map_pow,map_pow,pull_base_parameter,
    HahnSeries.single_pow,one_pow,HahnSeries.coeff_single_mul,one_mul,nsmul_eq_mul]

/-- Contraction of the `k`th step of the Laurent filtration. -/
def step (k : ℤ) : Set V := {v | ∀ i, Above (F.coord v i) k}

theorem mem_step {k : ℤ} {v : V} :
    v ∈ F.step k ↔ ∀ i, Above (F.coord v i) k := Iff.rfl

theorem pow_mem_step_iff (v : V) (k : ℤ) (s : ℕ) :
    z^s • v ∈ F.step k ↔ v ∈ F.step (k - s * (e : ℤ)) := by
  rw [mem_step,mem_step]
  constructor
  · intro h i m hm
    have hi := h i (m + s * (e : ℤ)) (by omega)
    rwa [coord_pow_coeff,add_sub_cancel_right] at hi
  · intro h i m hm
    rw [coord_pow_coeff]
    exact h i _ (by omega)

private theorem le_multiple (he : 0 < e) (s : ℕ) :
    (s : ℤ) ≤ s * (e : ℤ) := by
  exact le_mul_of_one_le_right (by omega) (by omega)

theorem step_absorbs (k : ℤ) (v : V) : ∃ s : ℕ, z^s • v ∈ F.step k := by
  obtain ⟨m,hm⟩ := (Set.finite_range fun i => (F.coord v i).order).bddBelow
  let s := (k - m).toNat
  refine ⟨s,(F.pow_mem_step_iff _ _ _).mpr fun i => Above.of_order ?_⟩
  have hi : m ≤ (F.coord v i).order := hm ⟨i,rfl⟩
  have hs := le_multiple he s
  unfold s at *
  omega

theorem parameter_step (k : ℤ) {v : V} (h : v ∈ F.step (k + (e : ℤ))) :
    ∃ w ∈ F.step k, v = z • w := by
  refine ⟨z⁻¹ • v,?_,(smul_inv_smul₀ (RatFunc.X_ne_zero : z ≠ 0) v).symm⟩
  have hi := F.pow_mem_step_iff (z⁻¹ • v) (k + (e : ℤ)) 1
  rw [pow_one,smul_inv_smul₀ (RatFunc.X_ne_zero : z ≠ 0),Nat.cast_one,one_mul,
    add_sub_cancel_right] at hi
  exact hi.mp h

theorem step_subset (k : ℤ) :
    ∃ s : ℕ, F.step k ⊆ lattice (fun i => (z^s)⁻¹ • F.basis i) := by
  obtain ⟨m,hm⟩ :=
    (Set.finite_range fun i : Fin n × Fin d => (F.inverse i.1 i.2).order).bddBelow
  let s := (-(m+k)).toNat
  have hs : 0 ≤ m + (k + s * (e : ℤ)) := by
    have hle := le_multiple he s
    unfold s at *
    omega
  refine ⟨s,fun v hv => ?_⟩
  have hw : z^s • v ∈ F.step (k + s * (e : ℤ)) :=
    (F.pow_mem_step_iff _ _ _).mpr (by rw [add_sub_cancel_right]; exact hv)
  refine ⟨fun i => F.basis.repr (z^s • v) i,fun i => regular_of_pull he ?_,?_⟩
  · rw [← congrFun (F.coord_recover (z^s • v)) i]
    intro a ha
    rw [Matrix.mulVec_apply,dotProduct,HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : m ≤ (F.inverse i j).order := hm ⟨(i,j),rfl⟩
    exact ((Above.of_order hj).mul (hw j)) _ (ha.trans_le hs)
  · simp only [smul_comm _ ((z^s)⁻¹),← Finset.smul_sum,Module.Basis.sum_repr,
      inv_smul_smul₀ (pow_ne_zero _ (RatFunc.X_ne_zero : z ≠ 0))]

/-- Uniform boundedness under all Laurent-polynomial-valued linear tests. -/
theorem step_bounded (k : ℤ) : Bounded (F.step k) := by
  obtain ⟨s,hs⟩ := F.step_subset k
  intro f
  obtain ⟨m,hm⟩ := lattice_bounded (fun i => (z^s)⁻¹ • F.basis i) f
  exact ⟨m,fun v hv => hm v (hs hv)⟩

end Frame

end
end BinomialPowerSums.GeometricObstruction.Ramified
