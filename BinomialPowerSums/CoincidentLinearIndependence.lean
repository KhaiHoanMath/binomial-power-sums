import BinomialPowerSums.CoincidentLinearRelation

/-!
# Joint linear independence of all canonical companions

Every exponent and every admissible companion index may occur, in both
families simultaneously. The extra entry `1` records the stronger fact
that a nonzero linear combination cannot be rational. This statement is
over `C(z)` and does not claim the remaining algebraic independence.
-/

namespace BinomialPowerSums.Coincident
open Finset PowerSeries CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

abbrev value (i : Index) : LaurentSeries ℂ := series (i.1.companion i.2)

def withOne : Option Index → LaurentSeries ℂ
  | none => 1
  | some i => value i

/-- The finite form, including the constant function. -/
theorem finite_with_one {ι : Type*} [Fintype ι] (I : ι → Index)
    (hI : Function.Injective I) :
    LinearIndependent (RatFunc ℂ) (fun o : Option ι => o.elim 1 (fun i => value (I i))) := by
  classical
  apply (LinearIndependent.iff_fractionRing (Polynomial ℂ) (RatFunc ℂ)).mp
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h : algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (c none) +
      ∑ i, algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (c (some i)) * value (I i) = 0 := by
    simpa only [Fintype.sum_option,Option.elim_none,Option.elim_some,Algebra.smul_def,mul_one] using hc
  have he : ∑ i, (c (some i) : ℂ⟦X⟧) *
      mk (fun n => ((I i).1.companion (I i).2 n : ℂ)) = (-c none : Polynomial ℂ) := by
    apply IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ)
    rw [map_sum]
    simp only [map_mul,Polynomial.coe_neg,map_neg]
    have hemb (P : Polynomial ℂ) :
        algebraMap ℂ⟦X⟧ (LaurentSeries ℂ) (P : ℂ⟦X⟧) =
          algebraMap (Polynomial ℂ) (LaurentSeries ℂ) P := by
      rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ)]
      exact RatFunc.coe_coe P
    simp_rw [hemb]
    exact eq_neg_of_add_eq_zero_right h
  have hz := polynomial_relation_zero I hI (fun i => c (some i)) (-c none) he
  intro o
  cases o with
  | some i => exact hz i
  | none =>
    have hn : algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (c none) = 0 := by simpa only [hz,map_zero,zero_mul,sum_const_zero,add_zero] using h
    apply FaithfulSMul.algebraMap_injective (Polynomial ℂ) (LaurentSeries ℂ)
    simpa only [map_zero] using hn

/-- All canonical companion series, together with `1`, are linearly
independent over the rational function field. There is no collision bound. -/
theorem all_with_one : LinearIndependent (RatFunc ℂ) withOne := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let t := s.filterMap (fun x => x) (by
    intro a b i ha hb
    simp only [Option.mem_def] at ha hb
    exact ha.trans hb.symm)
  let e (a : s) : Option t := match h : a.val with
    | none => none
    | some i => some ⟨i,(Finset.mem_filterMap (fun x : Option Index => x)).mpr ⟨a.val,a.property,h⟩⟩
  have he (a : s) : Option.map Subtype.val (e a) = a.val := by
    unfold e
    split <;> simp_all
  have hi : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    rw [← he a,← he b,h]
  have hx := (finite_with_one (fun a : t => a.val) Subtype.val_injective).comp e hi
  convert hx using 1
  funext a
  change withOne a.val = (e a).elim 1 (fun i => value i.val)
  rw [← he a]
  cases e a <;> rfl

/-- In particular all admissible canonical companions are jointly linearly
independent for all ordinary and alternating exponents at once. -/
theorem all_companions : LinearIndependent (RatFunc ℂ) value :=
  all_with_one.comp Option.some (Option.some_injective _)

end
end BinomialPowerSums.Coincident
