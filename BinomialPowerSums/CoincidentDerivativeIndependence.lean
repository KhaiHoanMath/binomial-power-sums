import BinomialPowerSums.CoincidentLinearIndependence
import BinomialPowerSums.HigherJetIndependence

/-!
# One arbitrary derivative of every canonical companion

The derivative order may be chosen independently for every family, exponent,
and admissible companion index. All these selected derivatives, together
with `1`, remain linearly independent over `C(z)`. This does not assert
independence of several derivatives of the same companion at once.
-/

namespace BinomialPowerSums.Coincident.Derivatives
open Finset Filter PowerSeries CompanionJets Companions ArithmeticTransfer
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Rational coefficient sequence of an iterated formal derivative. -/
def coefficients (u : ℕ → ℚ) (d n : ℕ) : ℚ :=
  coeff n ((PowerSeries.derivative ℚ)^[d] (mk u))

theorem series_coefficients (u : ℕ → ℚ) (d : ℕ) :
    series (coefficients u d) = jet u d := by
  rw [← PrimeJet.lift_mk]
  have he : mk (coefficients u d) = (PowerSeries.derivative ℚ)^[d] (mk u) := by
    ext n
    simp only [coeff_mk,coefficients]
  rw [he]
  exact PrimeJet.lift_derivatives u d

/-- Prime-weight extraction commutes with every fixed formal derivative. -/
theorem derivative_tracks {u v : ℕ → ℚ} (w : ℕ)
    (h : ∀ b, Tracks (fun p => (p:ℚ)^w * u (p+b)) (v b)) (d b : ℕ) :
    Tracks (fun p => (p:ℚ)^w * coefficients u d (p+b)) (coefficients v d b) := by
  induction d generalizing b with
  | zero => simpa only [coefficients,Function.iterate_zero_apply,coeff_mk] using h b
  | succ d ih =>
    have hp : Tracks (fun p => (p:ℚ)+(b:ℚ)+1) ((b:ℚ)+1) := by
      simpa only [zero_add] using (Tracks.prime.add (Tracks.const (b:ℚ))).add (Tracks.const 1)
    have hh := (ih (b+1)).mul hp
    convert hh using 1
    · funext p
      simp only [coefficients,Function.iterate_succ_apply',coeff_derivative,Nat.cast_add,
        Nat.add_assoc]
      ring
    · simp only [coefficients,Function.iterate_succ_apply',coeff_derivative]

variable (orders : Index → ℕ)

abbrev row (i : Index) := coefficients (i.1.companion i.2) (orders i)
abbrev target (i : Index) := coefficients (i.1.companion i.1.seedIndex) (orders i)

theorem row_tracks (i : Index) (b : ℕ) :
    Tracks (fun p => (p:ℚ)^(2*i.2.val) * row orders i (p+b))
      (amplitude i.1 i.2 * target orders i b) := by
  have h := derivative_tracks (2*i.2.val) (companion_tracks i.1 i.2) (orders i) b
  convert h using 1
  unfold target coefficients
  rw [coeff_iterate_derivative,coeff_iterate_derivative,coeff_mk,coeff_mk]
  ring

/-- Highest-weight extraction of a polynomial-coefficient relation. -/
theorem leading_polynomial_relation {ι : Type} [Fintype ι]
    (I : ι → Index) (J : ℕ) (hJ : ∀ i, (I i).2.val ≤ J)
    (P : ι → Polynomial ℂ) (Q : Polynomial ℂ)
    (he : ∑ i, (P i : ℂ⟦X⟧) * mk (fun n => (row orders (I i) n : ℂ)) = Q) :
    ∃ R : Polynomial ℂ, ∑ i, (P i : ℂ⟦X⟧) * mk (fun n =>
      ((if (I i).2.val = J then amplitude (I i).1 (I i).2 *
        target orders (I i) n else 0 : ℚ) : ℂ)) = R := by
  classical
  let D := (univ.sup fun i => (P i).natDegree) + Q.natDegree + 1
  have hd (i) : (P i).natDegree ≤ D := (le_sup (f := fun i => (P i).natDegree) (mem_univ i)).trans (by omega)
  have hq : Q.natDegree < D := by dsimp [D]; omega
  let v (i : ι) (n : ℕ) : ℚ := if (I i).2.val = J then
    amplitude (I i).1 (I i).2 * target orders (I i) n else 0
  let S : ℂ⟦X⟧ := ∑ i, (P i : ℂ⟦X⟧) * mk (fun n => (v i n : ℂ))
  have ht (n : ℕ) : coeff (n+D) S = 0 := by
    let a (t : ι × Fin (D+1)) : ℂ := (P t.1).coeff t.2.val
    let x (t : ι × Fin (D+1)) (p : ℕ) : ℚ :=
      (p:ℚ)^(2*J) * row orders (I t.1) (p+(n+(D-t.2.val)))
    let y (t : ι × Fin (D+1)) : ℚ := v t.1 (n+(D-t.2.val))
    have hxy (t) : Tracks (x t) (y t) := by
      have h := row_tracks orders (I t.1) (n+(D-t.2.val))
      by_cases hj : (I t.1).2.val = J
      · simpa only [x,y,v,hj,if_true] using h
      · simpa only [x,y,v,hj,if_false] using h.higher_weight (by have := hJ t.1; omega)
    have hz : ∀ᶠ p : ℕ in atTop, p.Prime → ∑ t, x t p • a t = 0 := by
      filter_upwards with p _
      have hh := congrArg (coeff (p+n+D)) he
      rw [map_sum,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < p+n+D)] at hh
      simp_rw [coeff_polynomial_mul _ _ D (hd _)] at hh
      rw [Fintype.sum_prod_type]
      calc
        _ = (p:ℂ)^(2*J) * ∑ i, ∑ k : Fin (D+1),
            (P i).coeff k.val * (row orders (I i) (p+n+(D-k.val)) : ℂ) := by
          simp only [mul_sum,x,a,Rat.smul_def,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro k _
          simp only [Nat.add_assoc]
          ring
        _ = 0 := by rw [hh,mul_zero]
    have hz' := transfer_linear_relation a hxy hz
    rw [Fintype.sum_prod_type] at hz'
    unfold S
    rw [map_sum]
    simp_rw [coeff_polynomial_mul _ _ D (hd _)]
    simpa only [a,y,Rat.smul_def,mul_comm] using hz'
  refine ⟨trunc D S,?_⟩
  change S = (trunc D S : ℂ⟦X⟧)
  ext n
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  · rename_i hn
    have hnD : D ≤ n := le_of_not_gt hn
    simpa only [Nat.sub_add_cancel hnD] using ht (n-D)

private theorem index_ext {a b : Index} (h : a.1 = b.1) (hj : a.2.val = b.2.val) : a = b := by
  obtain ⟨f,j⟩ := a
  obtain ⟨g,k⟩ := b
  cases h
  exact congrArg (Sigma.mk f) (Fin.ext hj)

/-- Every coefficient at the highest companion degree is zero; arbitrarily
many distinct labels are permitted at that degree. -/
theorem leading_coefficients_zero {ι : Type} [Fintype ι]
    (I : ι → Index) (hI : Function.Injective I) (J : ℕ)
    (hJ : ∀ i, (I i).2.val ≤ J) (P : ι → Polynomial ℂ) (Q : Polynomial ℂ)
    (he : ∑ i, (P i : ℂ⟦X⟧) * mk (fun n => (row orders (I i) n : ℂ)) = Q) :
    ∀ i, (I i).2.val = J → P i = 0 := by
  classical
  obtain ⟨R,hR⟩ := leading_polynomial_relation orders I J hJ P Q he
  let T := {i : ι // (I i).2.val = J}
  let F (t : T) := (I t.val).1
  have hF : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    apply hI
    exact index_ext h (a.property.trans b.property.symm)
  have hx : AlgebraicIndependent (RatFunc ℂ)
      (fun t : T => series (target orders (I t.val))) := by
    simpa only [target,series_coefficients,F] using
      LucasRelations.selected_seed_jets_independent F hF (fun t => orders (I t.val))
  have ht : ∑ t : T, (P t.val : ℂ⟦X⟧) *
      (C (amplitude (I t.val).1 (I t.val).2 : ℂ) *
        mk (fun n => (target orders (I t.val) n : ℂ))) = R := by
    rw [← hR]
    rw [← Finset.sum_subtype (p := fun i => (I i).2.val = J)
      (univ.filter (fun i => (I i).2.val = J)) (by simp)
      (fun i => (P i : ℂ⟦X⟧) * (C (amplitude (I i).1 (I i).2 : ℂ) *
        mk (fun n => (target orders (I i) n : ℂ))))]
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : (I i).2.val = J
    · simp only [hi,if_true]
      congr 1
      ext n
      simp [coeff_C_mul]
    · have hz : mk (fun _ : ℕ => (0 : ℂ)) = 0 := by ext n; simp
      simp [hi,hz]
  let a (t : T) : RatFunc ℂ := (P t.val : RatFunc ℂ) *
    (Polynomial.C (amplitude (I t.val).1 (I t.val).2 : ℂ) : RatFunc ℂ)
  have hl : ∑ t : T, algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (a t) *
      series (target orders (I t.val)) =
        algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (R : RatFunc ℂ) := by
    have h := congrArg (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)) ht
    rw [map_sum] at h
    convert h using 1
    · apply sum_congr rfl
      intro t _
      simp only [a,map_mul,← RatFunc.coe_coe,Polynomial.coe_C,series,LaurentSeries.coe_algebraMap]
      ring
    · exact (RatFunc.coe_coe R).symm
  have hz := affine_relation hx a (R : RatFunc ℂ) hl
  intro i hi
  let t : T := ⟨i,hi⟩
  have hamp : (Polynomial.C (amplitude (I i).1 (I i).2 : ℂ) : RatFunc ℂ) ≠ 0 := by
    apply (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
    apply Polynomial.C_ne_zero.mpr
    exact_mod_cast amplitude_ne_zero (I i).1 (I i).2
  have hp := (mul_eq_zero.mp (hz t)).resolve_right hamp
  apply RatFunc.algebraMap_injective ℂ
  simpa only [t,RatFunc.coePolynomial,map_zero] using hp

/-- No polynomial-coefficient linear combination of distinct canonical
companions is a polynomial, unless every coefficient is zero. -/
theorem polynomial_relation_zero {ι : Type} [Fintype ι]
    (I : ι → Index) (hI : Function.Injective I) (P : ι → Polynomial ℂ) (Q : Polynomial ℂ)
    (he : ∑ i, (P i : ℂ⟦X⟧) * mk (fun n => (row orders (I i) n : ℂ)) = Q) :
    ∀ i, P i = 0 := by
  classical
  intro i
  by_contra hi
  let T := {i : ι // P i ≠ 0}
  let : Nonempty T := ⟨⟨i,hi⟩⟩
  let J := univ.sup (fun t : T => (I t.val).2.val)
  have hbound (t : T) : (I t.val).2.val ≤ J := le_sup (f := fun t : T => (I t.val).2.val) (mem_univ t)
  have ht : ∑ t : T, (P t.val : ℂ⟦X⟧) *
      mk (fun n => (row orders (I t.val) n : ℂ)) = Q := by
    rw [← he]
    rw [← Finset.sum_subtype (p := fun i => P i ≠ 0)
      (univ.filter (fun i => P i ≠ 0)) (by simp)
      (fun i => (P i : ℂ⟦X⟧) * mk (fun n => (row orders (I i) n : ℂ))),
      Finset.sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases h : P t = 0 <;> simp [h]
  have hz := leading_coefficients_zero orders (fun t : T => I t.val)
    (hI.comp Subtype.val_injective) J hbound (fun t => P t.val) Q ht
  obtain ⟨t,_,hmax⟩ := Finset.exists_mem_eq_sup (univ : Finset T) univ_nonempty (fun t => (I t.val).2.val)
  exact t.property (hz t hmax.symm)


abbrev value (i : Index) : LaurentSeries ℂ := series (row orders i)

def withOne : Option Index → LaurentSeries ℂ
  | none => 1
  | some i => value orders i

/-- The finite form, including the constant function. -/
theorem finite_with_one {ι : Type} [Fintype ι] (I : ι → Index)
    (hI : Function.Injective I) :
    LinearIndependent (RatFunc ℂ) (fun o : Option ι => o.elim 1 (fun i => value orders (I i))) := by
  classical
  apply (LinearIndependent.iff_fractionRing (Polynomial ℂ) (RatFunc ℂ)).mp
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h : algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (c none) +
      ∑ i, algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (c (some i)) * value orders (I i) = 0 := by
    simpa only [Fintype.sum_option,Option.elim_none,Option.elim_some,Algebra.smul_def,mul_one] using hc
  have he : ∑ i, (c (some i) : ℂ⟦X⟧) *
      mk (fun n => (row orders (I i) n : ℂ)) = (-c none : Polynomial ℂ) := by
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
  have hz := polynomial_relation_zero orders I hI (fun i => c (some i)) (-c none) he
  intro o
  cases o with
  | some i => exact hz i
  | none =>
    have hn : algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (c none) = 0 := by simpa only [hz,map_zero,zero_mul,sum_const_zero,add_zero] using h
    apply FaithfulSMul.algebraMap_injective (Polynomial ℂ) (LaurentSeries ℂ)
    simpa only [map_zero] using hn

/-- All selected companion derivatives, together with `1`, are linearly
independent over the rational function field. There is no collision bound. -/
theorem all_with_one : LinearIndependent (RatFunc ℂ) (withOne orders) := by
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
  have hx := (finite_with_one orders (fun a : t => a.val) Subtype.val_injective).comp e hi
  convert hx using 1
  funext a
  change withOne orders a.val = (e a).elim 1 (fun i => value orders i.val)
  rw [← he a]
  cases e a <;> rfl

/-- In particular all selected canonical companion derivatives are jointly linearly
independent for all ordinary and alternating exponents at once. -/
theorem all_companions : LinearIndependent (RatFunc ℂ) (value orders) :=
  (all_with_one orders).comp Option.some (Option.some_injective _)

/-- A formulation using the project's standard derivative notation. -/
theorem all_selected_derivatives :
    LinearIndependent (RatFunc ℂ) (fun i : Index => jet (i.1.companion i.2) (orders i)) := by
  convert all_companions orders using 1
  funext i
  exact (series_coefficients (i.1.companion i.2) (orders i)).symm

end
end BinomialPowerSums.Coincident.Derivatives
