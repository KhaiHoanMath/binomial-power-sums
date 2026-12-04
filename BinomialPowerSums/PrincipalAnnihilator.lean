import BinomialPowerSums.OreProduct
import BinomialPowerSums.RecurrenceDescent
import BinomialPowerSums.TorusMoments

/-! # The monic irreducible annihilator of each binomial power sum -/

namespace BinomialPowerSums.PrincipalAnnihilator

open Finset Polynomial Filter FactorCriterion MinimalAnnihilator OreProduct
open scoped BigOperators

noncomputable section

private abbrev emb := algebraMap ℂ[X] (RatFunc ℂ)

private def coeffEmbedding := emb.comp (Polynomial.mapRingHom (Rat.castHom ℂ))

/-- Extend coefficients in the parameter field from ℚ to ℂ. -/
def ofRational : RatFunc ℚ →+* RatFunc ℂ :=
  RatFunc.liftRingHom coeffEmbedding (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    ((RatFunc.algebraMap_injective ℂ).comp (Polynomial.map_injective _ (Rat.castHom ℂ).injective)))

@[simp] theorem ofRational_poly (P : ℚ[X]) :
    ofRational (algebraMap ℚ[X] (RatFunc ℚ) P) = emb (P.map (Rat.castHom ℂ)) :=
  RatFunc.liftRingHom_algebraMap _ _ P

private theorem emb_ne {P : ℂ[X]} (h : P ≠ 0) : emb P ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr h

private theorem translate_fraction (t : ℕ) (U D : ℂ[X]) (hD : D ≠ 0) :
    translate t (emb U / emb D) =
      emb (U.comp (X+C (t:ℂ))) / emb (D.comp (X+C (t:ℂ))) := by
  let b := emb U / emb D
  have hx : emb b.num / emb b.denom = emb U / emb D := b.num_div_denom
  have he : b.num*D = U*b.denom := RatFunc.algebraMap_injective ℂ (by
    simp only [map_mul]
    exact (div_eq_div_iff (emb_ne b.denom_ne_zero) (emb_ne hD)).mp hx)
  apply (div_eq_div_iff (emb_ne (comp_X_add_C_ne_zero_iff.mpr b.denom_ne_zero))
    (emb_ne (comp_X_add_C_ne_zero_iff.mpr hD))).mpr
  simpa only [coe_compRingHom_apply,mul_comp,map_mul,b] using
    congrArg emb (congrArg (compRingHom (X+C (t:ℂ))) he)

/-- Zero extension of a finite shift coefficient vector. -/
def atShift {d : ℕ} (L : Fin (d+1) → RatFunc ℂ) (i : ℕ) : RatFunc ℂ :=
  if h : i < d+1 then L ⟨i,h⟩ else 0

/-- Express the coefficient identity `R=C L` for a left multiplier
with rational-function coefficients, including at every index above the support. -/
def LeftMultiple {d k : ℕ} (L : Fin (d+1) → RatFunc ℂ) (R : Fin (k+1) → RatFunc ℂ) : Prop :=
  ∃ c : Fin (k+1) → RatFunc ℂ, ∀ i : ℕ, atShift R i =
    ∑ t, c t * (if t.val ≤ i then translate t.val (atShift L (i-t.val)) else 0)

/-- Neither equality of shift coefficient vectors nor an equality after padding
can express a monic irreducible operator as two positive-order factors. -/
def Irreducible {d : ℕ} (L : Fin (d+1) → RatFunc ℂ) : Prop :=
  ∀ (a b : ℕ), d=(a+1)+(b+1) → ∀ (A : Fin ((a+1)+1) → RatFunc ℂ)
    (B : Fin ((b+1)+1) → RatFunc ℂ), ¬ ∀ i, atShift L i = atShift (product A B) i

/-- A monic generator of the annihilator left ideal, with its order and its
action on all complex solution germs. -/
structure IsPrincipal {d : ℕ} (f : ℕ → ℂ) (L : Fin (d+1) → RatFunc ℂ) : Prop where
  rational : ∃ Lq : Fin (d+1) → RatFunc ℚ, ∀ i, ofRational (Lq i) = L i
  leastOrder : HasLeastRecurrenceOrder f d
  first : L 0 ≠ 0
  monic : L (Fin.last d) = 1
  annihilates : Ann L f
  irreducible : Irreducible L
  common : ∀ v : ℕ → ℂ, Ann L v → (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0 →
    ∀ (k : ℕ) (R : Fin (k+1) → RatFunc ℂ), Ann R v ↔ Ann R f
  principal : ∀ (k : ℕ) (R : Fin (k+1) → RatFunc ℂ), Ann R f → LeftMultiple L R

/-- A nonzero solution of the monic generator has the same least order as
the original sequence, including for polynomial recurrences that only hold
eventually. -/
theorem IsPrincipal.leastOrder_of_solution {d : ℕ} {f v : ℕ → ℂ}
    {L : Fin (d+1) → RatFunc ℂ} (h : IsPrincipal f L) (hv : Ann L v)
    (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0) : HasLeastRecurrenceOrder v d := by
  obtain ⟨P,hP,hvP⟩ := MinimalSolutionTransfer.clear_operator L
  have hl : L (Fin.last d) ≠ 0 := by rw [h.monic]; exact one_ne_zero
  refine ⟨⟨P,(hP 0).mpr h.first,(hP (Fin.last d)).mpr hl,eventually_atTop.mp ((hvP v).mpr hv)⟩,?_⟩
  rintro k ⟨Q,h0,hk,N,H⟩
  have he := (h.common v hv hn k (ofPolynomial k Q)).mp
    ((ann_ofPolynomial_iff k Q v).mpr (eventually_atTop.mpr ⟨N,H⟩))
  exact h.leastOrder.2 ⟨Q,h0,hk,eventually_atTop.mp ((ann_ofPolynomial_iff k Q f).mp he)⟩

/-- At the least width, a prescribed highest coefficient determines the
entire annihilator. -/
private theorem equal_of_least {d : ℕ} {f : ℕ → ℂ} (h : HasLeastRecurrenceOrder f d)
    (R L : Fin (d+1) → RatFunc ℂ) (hr : Ann R f) (hl : Ann L f)
    (he : R (Fin.last d) = L (Fin.last d)) : R = L := by
  let T (i : Fin (d+1)) := R i - L i
  have ht (i : Fin (d+1)) : ∀ᶠ n : ℕ in atTop,
      RatFunc.eval (RingHom.id ℂ) (n:ℂ) (T i) =
        RatFunc.eval (RingHom.id ℂ) (n:ℂ) (R i) - RatFunc.eval (RingHom.id ℂ) (n:ℂ) (L i) := by
    filter_upwards [ArithmeticTransfer.eventually_eval_ne_zero (T i).denom_ne_zero,
      ArithmeticTransfer.eventually_eval_ne_zero (L i).denom_ne_zero] with n h1 h2
    apply eq_sub_iff_add_eq.mpr
    rw [← RatFunc.eval_add _ _ h1 h2, show T i + L i = R i by simp [T]]
  have hann : Ann T f := by
    filter_upwards [eventually_all.mpr ht,hr,hl] with n H hR hL
    unfold applyOp at *
    simp_rw [H,sub_mul]
    rw [sum_sub_distrib,hR,hL,sub_self]
  obtain ⟨P,hP,hv⟩ := MinimalSolutionTransfer.clear_operator T
  have hPd : P d=0 := by
    by_contra hdn
    exact ((hP (Fin.last d)).mp hdn) (sub_eq_zero.mpr he)
  have hv' := (hv f).mpr hann
  funext i
  by_cases hi : i.val=d
  · exact (show i = Fin.last d from Fin.ext hi) ▸ he
  · have hlt : i.val < d := by have := i.isLt; omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    subst d
    have hshort : Vanishes k P f :=
      hv'.mono (fun n hn => (action_drop P k f n hPd).symm.trans hn)
    have hz := minimalWidth_of_least h k (Nat.lt_succ_self _) P hshort i.val (by omega)
    apply sub_eq_zero.mp
    by_contra hne
    exact ((hP i).mpr hne) hz

/-- Uniqueness holds on every nonzero solution germ as well as on the
original sequence. -/
theorem IsPrincipal.unique_on_solution {d : ℕ} {f v : ℕ → ℂ}
    {L : Fin (d+1) → RatFunc ℂ} (h : IsPrincipal f L) (hv : Ann L v)
    (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0) (R : Fin (d+1) → RatFunc ℂ)
    (hr : Ann R v) (hrm : R (Fin.last d) = 1) : R=L :=
  equal_of_least h.leastOrder R L ((h.common v hv hn d R).mp hr) h.annihilates (hrm.trans h.monic.symm)

/-- Divide all coefficients by the coefficient of the highest shift. -/
def monic (d : ℕ) (M : Coefficients) (i : Fin (d+1)) : RatFunc ℂ := emb (M i.val) / emb (M d)

private theorem monic_ann {d : ℕ} (M : Coefficients) (hd : M d ≠ 0) (v : ℕ → ℂ) :
    Ann (monic d M) v ↔ Vanishes d M v := by
  have hn : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (d+1), (M d).eval (n:ℂ) *
      RatFunc.eval (RingHom.id ℂ) (n:ℂ) (monic d M i) = (M i).eval (n:ℂ) := by
    refine eventually_all.mpr (fun i => ?_)
    have hh : emb (M d) * monic d M i = emb (M i) := by
      simp [monic,emb_ne hd, mul_div_cancel₀]
    filter_upwards [ArithmeticTransfer.eventually_eval_ne_zero (emb (M d)).denom_ne_zero,
      ArithmeticTransfer.eventually_eval_ne_zero (monic d M i).denom_ne_zero] with n hl hr
    have he := congrArg (RatFunc.eval (RingHom.id ℂ) (n:ℂ)) hh
    rw [RatFunc.eval_mul _ _ hl hr] at he
    simpa [emb,RatFunc.eval_algebraMap] using he
  have he : ∀ᶠ n : ℕ in atTop, applyOp (monic d M) v n = 0 ↔ action d M v n = 0 := by
    filter_upwards [hn, ArithmeticTransfer.eventually_eval_ne_zero hd] with n h hne
    have hh : (M d).eval (n:ℂ) * applyOp (monic d M) v n = action d M v n := by
      unfold applyOp action
      rw [← Fin.sum_univ_eq_sum_range,mul_sum]
      exact sum_congr rfl (fun i _ => by rw [← mul_assoc,h i])
    simp [← hh,hne]
  exact ⟨fun h => (he.and h).mono (fun _ H => H.1.mp H.2),
    fun h => (he.and h).mono (fun _ H => H.1.mpr H.2)⟩

private theorem monic_leftMultiple {d : ℕ} {f : ℕ → ℂ} (M : Coefficients)
    (hd : M d ≠ 0) (hm : HasLeastRecurrenceOrder f d) (hf : Vanishes d M f)
    {k : ℕ} (R : Fin (k+1) → RatFunc ℂ) (hr : Ann R f) : LeftMultiple (monic d M) R := by
  obtain ⟨c,hc⟩ := every_annihilator_left_multiple M hd hm hf R hr
  refine ⟨fun t => c t * emb ((M d).comp (X+C (t.val:ℂ))),fun i => ?_⟩
  rw [show atShift R i = _ from hc i]
  apply sum_congr rfl
  intro t _
  by_cases hi : t.val ≤ i
  · by_cases hj : i-t.val < d+1
    · have hj' : i-t.val ≤ d := by omega
      simp only [translated,truncate,hi,if_true,hj',atShift,dif_pos hj,monic,translate_fraction _ _ _ hd]
      have hne : emb ((M d).comp (X+C (t.val:ℂ))) ≠ 0 := emb_ne (comp_X_add_C_ne_zero_iff.mpr hd)
      field_simp
    · have hj' : ¬i-t.val ≤ d := by omega
      simp [translated,truncate,hi,hj',atShift,hj,translate]
  · simp [translated,hi]

private theorem monic_irreducible {d : ℕ} (M : Coefficients) (h0 : M 0 ≠ 0) (hd : M d ≠ 0)
    (hirred : MinimalSolutionTransfer.NoProperRightFactor d M) : Irreducible (monic d M) := by
  intro a b h A B he
  subst d
  have heq : monic ((a+1)+(b+1)) M = product A B := by
    funext i
    simpa only [atShift,dif_pos i.isLt] using he i.val
  have hfirst : product A B 0 ≠ 0 := by simpa [← heq,monic] using div_ne_zero (emb_ne h0) (emb_ne hd)
  have hlast : product A B (Fin.last _) ≠ 0 := by simp [← heq,monic,emb_ne hd]
  have hB0 : B 0 ≠ 0 := fun hB => hfirst (OreProduct.first_right A B hB)
  have hBl : B (Fin.last (b+1)) ≠ 0 := fun hB => hlast (OreProduct.last_right A B hB)
  obtain ⟨v,hv,hnot⟩ := hirred b (by omega) B hB0 hBl
  exact hnot ((monic_ann M hd v).mp (heq ▸ ann_product A B v hv))

private theorem rational_choice (f : ℕ → ℂ) (u : ℕ → ℚ) (hu : ∀ n, (u n:ℂ) = f n)
    {d : ℕ} (hm : HasPolynomialRecurrence f d) :
    ∃ P : ℕ → ℚ[X], P 0 ≠ 0 ∧ P d ≠ 0 ∧ Vanishes d (fun i => (P i).map (Rat.castHom ℂ)) f := by
  rw [← funext hu] at hm ⊢
  obtain ⟨P,h0,hd,N,H⟩ := hm.to_rational
  refine ⟨P,h0,hd,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn
  have he (i : ℕ) : ((P i).map (Rat.castHom ℂ)).eval (n:ℂ) = (((P i).eval (n:ℚ) : ℚ) : ℂ) := by
    simpa only [map_natCast,Rat.coe_castHom] using Polynomial.eval_map_apply (f := Rat.castHom ℂ) (p := P i) (n : ℚ)
  unfold action
  simp only [he]
  exact_mod_cast H n hn

private theorem exists_principal (f : ℕ → ℂ) (u : ℕ → ℚ) (hur : ∀ n, (u n:ℂ) = f n) (U : ℕ) (hu : ∃ d ≤ U, HasPolynomialRecurrence f d)
    (hn : ∀ n, f n ≠ 0)
    (H : ∀ {d} (M : Coefficients), M d ≠ 0 → HasLeastRecurrenceOrder f d → Vanishes d M f →
      MinimalSolutionTransfer.NoProperRightFactor d M ∧
        ∀ {v : ℕ → ℂ}, Vanishes d M v → (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0 →
          ∀ {k : ℕ} (R : Fin (k+1) → RatFunc ℂ), Ann R v ↔ Ann R f) :
    ∃ d, 0 < d ∧ d ≤ U ∧ ∃ L : Fin (d+1) → RatFunc ℂ, IsPrincipal f L := by
  classical
  obtain ⟨q,hq,hrec⟩ := hu
  have ex : ∃ d, HasPolynomialRecurrence f d := ⟨q,hrec⟩
  let d := Nat.find ex
  have hm : HasLeastRecurrenceOrder f d := ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  have hpos : 0 < d := Nat.pos_of_ne_zero (fun h => no_order_zero hn (h ▸ hm.1))
  obtain ⟨P,hP0,hPd,hf⟩ := rational_choice f u hur hm.1
  let M : Coefficients := fun i => (P i).map (Rat.castHom ℂ)
  have h0 : M 0 ≠ 0 := Polynomial.map_ne_zero hP0
  have hd : M d ≠ 0 := Polynomial.map_ne_zero hPd
  let ι := algebraMap ℚ[X] (RatFunc ℚ)
  have hrat : ∃ Lq : Fin (d+1) → RatFunc ℚ, ∀ i, ofRational (Lq i) = monic d M i :=
    ⟨fun i => ι (P i.val) / ι (P d), fun i => by simp [ι,monic,M]⟩
  obtain ⟨hir,hcommon⟩ := H M hd hm hf
  refine ⟨d,hpos,(Nat.find_min' ex hrec).trans hq,monic d M,
    ⟨hrat,hm,div_ne_zero (emb_ne h0) (emb_ne hd),div_self (emb_ne hd),
    (monic_ann M hd f).mpr hf,monic_irreducible M h0 hd hir,?_,?_⟩⟩
  · intro v hv hne k R
    exact hcommon ((monic_ann M hd v).mp hv) hne R
  · intro k R hr
    exact monic_leftMultiple M hd hm hf R hr

/-- Every positive ordinary exponent has a monic irreducible minimal operator.
It generates the entire annihilator left ideal and is the minimal operator
of every nonzero solution in its complex solution space. -/
theorem ordinary (r : ℕ) (hr : 0 < r) :
    ∃ d, 0 < d ∧ d ≤ (r+1)/2 ∧ ∃ L : Fin (d+1) → RatFunc ℂ,
      IsPrincipal (fun n => (BinomialPowerSums.ordinary r n : ℂ)) L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  apply exists_principal (u := fun n => (BinomialPowerSums.ordinary (s+1) n : ℚ))
  · simp
  · obtain ⟨d,hd,h⟩ := ordinary_order_upper_bound hr
    exact ⟨d,hd,by simpa using h.of_rational (K:=ℂ)⟩
  · exact fun n => by exact_mod_cast (ordinary_pos _ n).ne'
  · intro d M hd hm hf
    exact ⟨MinimalSolutionTransfer.ordinary_irreducible M hd hm hf,
      fun {_} hv hn {_} R => MinimalSolutionTransfer.ordinary_ann_iff M hd hm hf hv hn R⟩

/-- The same monic irreducible generator and solution-germ characterization
hold for the normalized alternating family of exponent at least two. -/
theorem alternating (r : ℕ) (hr : 2 ≤ r) :
    ∃ d, 0 < d ∧ d ≤ r/2 ∧ ∃ L : Fin (d+1) → RatFunc ℂ,
      IsPrincipal (fun n => (BinomialPowerSums.alternating r n : ℂ)) L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  apply exists_principal (u := fun n => (BinomialPowerSums.alternating (s+1) n : ℚ))
  · simp
  · obtain ⟨d,hd,h⟩ := alternating_order_upper_bound hr
    exact ⟨d,hd,by simpa using h.of_rational (K:=ℂ)⟩
  · exact fun n => by exact_mod_cast (TorusSymbol.alternating_pos hr n).ne'
  · intro d M hd hm hf
    have hs : 0 < s := by omega
    exact ⟨MinimalSolutionTransfer.alternating_irreducible hs M hd hm hf,
      fun {_} hv hn {_} R => MinimalSolutionTransfer.alternating_ann_iff hs M hd hm hf hv hn R⟩

end
end BinomialPowerSums.PrincipalAnnihilator
