import BinomialPowerSums.OrdinaryCriticalTaylor
import BinomialPowerSums.SeedMixtureShift

/-!
# A polynomial relation with invertible last coefficient at a chosen point

A family of rational vectors with uniformly bounded pole order at a
place admits a relation of finite length whose last coefficient does
not vanish there. First replace a vector by its polynomial numerator,
using only denominators prime to the place after a common scaling.
Then apply Noetherianity to the module spanned by those numerators.
-/

namespace BinomialPowerSums.SeedGalois.Critical

open Polynomial PrimeJet Finset
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Taylor : Subring L := RingHom.range emb

variable {n : ℕ} {z : ℂ}

theorem regular_poly (p : ℂ[X]) : place z (algebraMap ℂ[X] K p) ∈ Taylor :=
  ⟨_,(place_poly z p).symm⟩

theorem clear_family {ι : Type} [Fintype ι] (w : K)
    (hw : ∃ u : ℂ⟦X⟧, place z w = emb u * emb PowerSeries.X) (v : ι → L) :
    ∃ m : ℕ, ∀ i, place z (w^m) * v i ∈ Taylor := by
  obtain ⟨u,hu⟩ := hw
  have hh (i) : ∃ m : ℕ, emb PowerSeries.X ^ m * v i ∈ Taylor := by
    obtain ⟨m,f,h⟩ := SeedMixture.laurent_shift (v i)
    rw [ComplexSeed.jet, Function.iterate_zero_apply, Algebra.smul_def, map_pow] at h
    refine ⟨m,PowerSeries.mk f,?_⟩
    rw [show algebraMap K L RatFunc.X = emb PowerSeries.X from by
      change algebraMap K L RatFunc.X = (HahnSeries.ofPowerSeries ℤ ℂ) PowerSeries.X
      simp] at h
    exact h
  choose m hm using hh
  let N := univ.sup m
  refine ⟨N,fun i => ?_⟩
  have hle : m i ≤ N := le_sup (mem_univ i)
  rw [map_pow,hu,mul_pow,mul_assoc]
  apply Taylor.mul_mem (Taylor.pow_mem ⟨u,rfl⟩ _)
  rw [← Nat.sub_add_cancel hle,pow_add,mul_assoc]
  exact Taylor.mul_mem (Taylor.pow_mem ⟨_,rfl⟩ _) (hm i)

theorem regular_denominator (a : K) (ha : place z a ∈ Taylor) : a.denom.eval z ≠ 0 := by
  obtain ⟨p,hp⟩ := ha
  have hne := (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] K)).mpr (RatFunc.denom_ne_zero a)
  have h : algebraMap ℂ[X] K a.num = algebraMap ℂ[X] K a.denom * a := by
    conv => rhs; arg 2; rw [← a.num_div_denom]
    exact (mul_div_cancel₀ _ hne).symm
  have ht := congrArg (place z) h
  rw [map_mul,place_poly,place_poly,← hp,← map_mul] at ht
  have he := congrArg PowerSeries.constantCoeff (emb_injective ht)
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,
    taylor_coeff_zero] at he
  intro hd
  have hnum : a.num.eval z = 0 := by
    rw [he, PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,taylor_coeff_zero,
      hd,zero_mul]
  obtain ⟨b,c,hbc⟩ := a.isCoprime_num_denom
  have := congrArg (Polynomial.eval z) hbc
  simp [hd,hnum] at this

theorem clear_vector (v : Fin n → K) (hv : ∀ i, place z (v i) ∈ Taylor) :
    ∃ (q : ℂ[X]) (a : Fin n → ℂ[X]), q.eval z ≠ 0 ∧
      ∀ i, algebraMap ℂ[X] K (a i) = algebraMap ℂ[X] K q * v i := by
  let d (i) := (v i).denom
  refine ⟨∏ i, d i,fun i => (∏ j ∈ univ.erase i, d j) * (v i).num,?_,?_⟩
  · rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => regular_denominator _ (hv i)
  intro i
  rw [← prod_erase_mul _ d (mem_univ i),map_mul,map_mul,mul_assoc]
  congr 1
  have hne := (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] K)).mpr
    (RatFunc.denom_ne_zero (v i))
  conv => rhs; arg 2; rw [← (v i).num_div_denom]
  exact (mul_div_cancel₀ _ hne).symm

private theorem noetherian_relation (a : ℕ → Fin n → ℂ[X]) :
    ∃ (d : ℕ) (p : Fin (d+1) → ℂ[X]), p (Fin.last d) = 1 ∧
      ∑ i,p i • a i.val = 0 := by
  let S (d : ℕ) := Submodule.span ℂ[X] (Set.range (fun i : Fin d => a i.val))
  obtain ⟨_,⟨d,rfl⟩,hmax⟩ :=
    (IsNoetherian.wf (R:=ℂ[X]) (M:=Fin n → ℂ[X]) inferInstance).has_min
      (Set.range S) ⟨_,0,rfl⟩
  have hle : S d ≤ S (d+1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.castSucc,rfl⟩
  have he := hle.eq_of_not_lt (hmax _ ⟨d+1,rfl⟩)
  have ha : a d ∈ S d := by
    rw [he]
    exact Submodule.subset_span ⟨Fin.last d,rfl⟩
  obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ[X]).mp ((S d).neg_mem ha)
  refine ⟨d,Fin.lastCases 1 q,by simp,?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.val_castSucc,Fin.lastCases_last,Fin.val_last,
    one_smul,hq,neg_add_cancel]

theorem polynomial_relation (v : ℕ → Fin n → K) (b : K) (hb : b ≠ 0)
    (h : ∀ j i, place z (b * v j i) ∈ Taylor) :
    ∃ (d : ℕ) (p : Fin (d+1) → ℂ[X]), (p (Fin.last d)).eval z ≠ 0 ∧
      ∑ i,algebraMap ℂ[X] K (p i) • v i.val = 0 := by
  choose q a hq ha using fun j => clear_vector (fun i => b*v j i) (h j)
  obtain ⟨d,p,hp,he⟩ := noetherian_relation a
  refine ⟨d,fun i => p i * q i.val,?_,?_⟩
  · dsimp only
    rw [hp,one_mul]
    exact hq _
  funext i
  apply mul_left_cancel₀ hb
  rw [Pi.zero_apply,mul_zero,Finset.sum_apply,mul_sum]
  have hh := congrArg (algebraMap ℂ[X] K) (congrFun he i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,ha,
    map_zero] at hh
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hh
  rw [Pi.smul_apply,smul_eq_mul,map_mul]
  ring

end
end BinomialPowerSums.SeedGalois.Critical
