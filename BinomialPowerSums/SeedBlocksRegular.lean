import BinomialPowerSums.SeedBlocksBalanced
import BinomialPowerSums.SeedBlocksIntegral
import BinomialPowerSums.SeedBlocksDegree
import BinomialPowerSums.OrdinaryCriticalMotion

/-!
# Regularity of all algebraic elements of the seed solution field

The horizontal functionals applied to the derivatives of a cyclic
vector satisfy the same higher-order equation as the seed. The Euler
lattice uses this higher order and can be redundant.
-/

namespace BinomialPowerSums.SeedGalois.Infinity

open PascalRows ComplexSeed Polynomial
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 6000

variable {E : Type} [Field E] [Algebra K E] [Differential E] [DifferentialAlgebra K E]
  {n d : ℕ} {u : ℕ → ℂ}
local notation "X₀" => (RatFunc.X : K)
local notation "ι" => algebraMap K E
local notation "π" => algebraMap ℂ[X] K

def col (f : ℕ → E) (i : ℕ) := (ι X₀)^i * f i

theorem scaled_system (Q : Fin (d+1) → ℂ[X]) (hq : Q (Fin.last d) ≠ 0)
    (hdeg : ∀ i, (Q i).natDegree ≤ (Q (Fin.last d)).natDegree)
    (f : ℕ → E) (hf : ∀ i, (f i)′ = f (i+1))
    (he : ∑ i, ι (π (Q i)) * col f i.val = 0)
    (hd : 0 < d) (j : ℕ) : Good (f j) := by
  let s := Set.range (fun i : Fin d => col f i.val)
  let M := Submodule.span O s
  have hmem (i : ℕ) (hi : i < d) : col f i ∈ M := Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hl : col f d ∈ M := by
    let a := π (Q (Fin.last d))
    have hn : a ≠ 0 := RatFunc.algebraMap_ne_zero hq
    let t (i : Fin (d+1)) := ι (π (Q i)/a) * col f i.val
    have hs : ∑ i, t i = 0 := by
      simp only [t,div_eq_mul_inv,map_mul,mul_right_comm _ (ι a⁻¹),← Finset.sum_mul,he,zero_mul]
    rw [Fin.sum_univ_castSucc,add_eq_zero_iff_eq_neg'] at hs
    have ht (i : Fin d) : t i.castSucc ∈ M := by
      apply mul_mem _ (divide hn ?_) (hmem _ i.isLt)
      unfold a
      rw [RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
      exact_mod_cast hdeg _
    have hlt : t (Fin.last d) ∈ M := hs.symm ▸ M.neg_mem (M.sum_mem (fun i _ => ht i))
    change ι (a / a) * col f d ∈ M at hlt
    rwa [div_self hn,map_one,one_mul] at hlt
  have hm : Stable M := by
    apply stable_span
    rintro _ ⟨i,rfl⟩
    have ht : col f (i.val+1) ∈ M := by
      rcases (Nat.succ_le_of_lt i.isLt).eq_or_lt with h|h
      · rwa [show i.val+1=d from h]
      exact hmem _ h
    change euler (col f i.val) ∈ M
    rw [col,euler_scaled,hf]
    exact M.add_mem ht (mul_mem M (by simp) (hmem i.val i.isLt))
  induction j with
  | zero =>
    exact ⟨M,Submodule.fg_span (Set.finite_range _),hm,by simpa [col] using hmem 0 hd⟩
  | succ j ih => rw [← hf]; exact ih.deriv

private theorem jet_sum (Q : Fin d → ℂ[X])
    (he : (∑ j, (Q j : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[j.val] (PowerSeries.mk u)) = 0) :
    ∑ j, π (Q j) • ComplexSeed.jet u j.val = 0 := by
  have h := congrArg PrimeJet.emb he
  rw [map_sum,map_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_mul,Algebra.smul_def]
  change (((Q i : K) : L) * _) = _
  rw [← RatFunc.coe_coe]
  rfl

private theorem transfer_row (hm : Least u n) (P : Fin d → K)
    (he : ∑ i, P i • ComplexSeed.jet u i.val = 0) :
    ∑ i, P i • seedCoordinates u hm i.val = 0 := by
  let ψ : (Fin n → K) →ₗ[K] L :=
    (spanJets u n).subtype.comp (SeedGalois.coordinates hm).toLinearMap
  have hi : Function.Injective ψ := fun _ _ h =>
    (SeedGalois.coordinates hm).injective (Subtype.ext h)
  have hψ (k : ℕ) : ψ (seedCoordinates u hm k) = ComplexSeed.jet u k := seedCoordinates_val u hm k
  apply hi
  simp only [map_sum,map_smul,hψ,map_zero,he]

variable [Algebra ℂ E] [IsScalarTower ℂ K E]

omit [IsScalarTower ℂ K E] in
theorem basis_good (B : Frame n E) (hm : Least u n) (hB : B.D = connection hm)
    (hbal : Balanced u) (i : Fin n) (j : ℕ) : Good (B.u i (seedCoordinates u hm j)) := by
  obtain ⟨d,Q,hd,hq,hdeg,he⟩ := hbal
  let f (k) := B.u i (seedCoordinates u hm k)
  have hf (k) : (f k)′ = f (k+1) := by
    unfold f
    rw [B.horizontal,hB,seedCoordinates_deriv]
  apply scaled_system Q hq hdeg f hf _ hd
  have h := congrArg (B.u i) (transfer_row hm (fun j => π (Q j * X^j.val))
    (jet_sum (fun j => Q j * X^j.val) he))
  rw [map_sum,map_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
  rw [map_smul,Algebra.smul_def,map_mul,map_pow,RatFunc.algebraMap_X,map_mul,map_pow,mul_assoc]
  rfl

omit [IsScalarTower ℂ K E] in
theorem generated_good (B : Frame n E) (hgen : B.field = ⊤)
    (hm : Least u n) (hB : B.D = connection hm) (hbal : Balanced u)
    {x : E} (hx : IsAlgebraic K x) : Good x := by
  rw [Frame.field,PeriodSubquotient.Connection.solutionField_eq_basis (Pi.basisFun K (Fin n))] at hgen
  refine good_algebraic (fractions ?_ hgen) hx
  rintro _ ⟨⟨i,j⟩,rfl⟩
  have h := basis_good B hm hB hbal i j.val
  rw [seedCoordinates_fin] at h
  simp only [Pi.basisFun_apply]
  exact h

end
end BinomialPowerSums.SeedGalois.Infinity
