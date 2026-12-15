import BinomialPowerSums.CompleteMixedBoundary

/-!
# Joint separation of ordinary and signed logarithmic profiles

The signed exponent indexed by `s` is `s+1`. All leading spectral values
of the two families are distinct. Clearing denominators below the
largest member of a putative relation gives a convergent multiplier
that contradicts the corresponding endpoint obstruction.
-/

namespace BinomialPowerSums.CompleteMixed

open Finset PowerSeries Coincident HarmonicRank HarmonicDigits DigitTangent
  SignedFreedom SignedFreedom.Digits Spectra CompanionJets
open LucasRelations (Normalized)
open scoped PowerSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev Tag := Exponent × Bool

def profile : Tag → ℚ⟦X⟧
  | (r,false) => normalized r.val
  | (s,true) => logNormalized s.val

def height : Tag → ℝ
  | (r,false) => 2^r.val
  | (s,true) => alternatingValue (s.val+1) 0

def barrier : Tag → ℝ
  | (_,false) => 0
  | (s,true) => alternatingValue (s.val+1) 1

def D : Tag → ℝ⟦X⟧
  | (r,false) => toReal (seed r.val)
  | (s,true) => evenSeries s.val

def N : Tag → ℝ⟦X⟧
  | (r,false) => toReal (HarmonicDigits.harmonic r.val)
  | (s,true) => toReal (logSeries s.val)

theorem D_mul (t : Tag) : D t * toReal (profile t) = N t := by
  rcases t with ⟨r,_|_⟩
  · rw [D,profile,N,toReal,toReal,← map_mul,seed_normalized]
    rfl
  · rw [D,profile,N,toReal,evenSeries,← map_mul,log_seed_normalized]
    rfl

theorem D_normal (t : Tag) : Normalized (D t) := by
  rcases t with ⟨r,_|_⟩
  · constructor
    · intro n
      simp only [D,toReal,coeff_map,Rat.coe_castHom,coeff_seed,Rat.cast_natCast]
      positivity
    · simp [D,toReal]
  · constructor
    · intro n
      simp only [D,evenSeries,coeff_map,Rat.coe_castHom,HalfBlocks.F,coeff_mk,Rat.cast_intCast]
      exact_mod_cast (TorusSymbol.alternating_pos (by have := r.property; omega :
        2 ≤ r.val+1) n).le
    · simp [D]

theorem height_injective : Function.Injective height := by
  let t : Tag → Bool × ℕ := fun z ↦ (z.2,if z.2 then z.1.val+1 else z.1.val)
  have he (z) : height z = leadingValue (t z) := by
    rcases z with ⟨s,_|_⟩ <;> simp [height,t,leadingValue,ordinaryValue,angle]
  have hm (z) : t z ∈ {f : Bool × ℕ | 3 ≤ f.2} := by
    rcases z with ⟨s,_|_⟩ <;> simp [t] <;> have := s.property <;> omega
  rintro ⟨s,b⟩ ⟨r,c⟩ h
  rw [he,he] at h
  have hh := leadingValue_injOn (hm _) (hm _) h
  cases b <;> cases c <;> simp [t] at hh ⊢ <;> exact Subtype.ext hh

theorem threshold (t : Tag) : max (barrier t) 0 < height t := by
  rcases t with ⟨s,_|_⟩
  · simp [barrier,height]
  · have hs := s.property
    let z : Fin ((s.val+1)/2) := ⟨0,by omega⟩
    let i : Fin ((s.val+1)/2) := ⟨1,by omega⟩
    rw [barrier,height]
    have h := (alternating_strictAnti (s.val+1)) (show z < i from Nat.zero_lt_one)
    exact max_lt h (alternatingValue_pos (s.val+1) z)

private theorem of_value {f : ℚ⟦X⟧} {y R : ℝ} (hR : 0 < R)
    (h : RealEvaluation.HasValue (R⁻¹) f y) : Converges R (toReal f) := by
  apply (HasSum.summable h).abs.congr
  intro n
  rw [toReal,coeff_map,Rat.coe_castHom,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hR) _),
    inv_pow,div_eq_mul_inv]

theorem converges (t : Tag) {R : ℝ} (h : height t < R) :
    Converges R (D t) ∧ Converges R (N t) := by
  have hp := (le_max_right _ _).trans_lt ((threshold t).trans h)
  rcases t with ⟨r,_|_⟩
  · have hr := r.property
    have h1 : (2:ℝ)^r.val / 2^0 * ‖R⁻¹‖ < 1 := by
      rw [pow_zero,div_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        ←div_eq_mul_inv,div_lt_one hp]
      exact h
    constructor
    · apply of_value (y:=seedValue r.val 0 R⁻¹) hp
      simpa using seed_hasValue r.val 0 (by omega) h1
    · apply of_value (y:=r.val * rawValue r.val 0 R⁻¹) hp
      simpa using harmonic_hasValue r.val 0 (by omega) h1
  · have hs : 1 ≤ r.val := le_trans (by decide) r.property
    have hx : Converges R X := by
      apply summable_of_ne_finset_zero (s := {1})
      intro n hn
      simp [coeff_X, show n ≠ 1 by simpa using hn]
    rw [N,log_eq]
    exact ⟨(pair_converges hs h).1,hx.mul (log_converges hs h) hp⟩

private theorem clear_lower (a : Tag → ℚ) (T : Finset Tag) {R : ℝ} (hR : 0 < R)
    (ht : ∀ t ∈ T, height t < R) :
    ∃ A : ℝ⟦X⟧, Normalized A ∧ Converges R A ∧
      Converges R (A * ∑ t ∈ T, (a t:ℝ) • toReal (profile t)) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨1,Normalized.one,Converges.one R, by simp [Converges.zero]⟩
  | @insert i T hi ih =>
    obtain ⟨A,hA,ha,hb⟩ := ih (fun j hj => ht j (mem_insert_of_mem hj))
    obtain ⟨he,ho⟩ := converges i (ht i (mem_insert_self _ _))
    refine ⟨A * D i,hA.mul (D_normal i),ha.mul he hR,?_⟩
    rw [sum_insert hi,mul_add,mul_assoc,mul_smul_comm,D_mul,
      PowerSeries.smul_eq_C_mul,mul_comm A (D i),mul_assoc (D i)]
    exact (ha.mul ((Converges.const _ _).mul ho hR) hR).add (he.mul hb hR) hR

private theorem small_support (T : Finset Tag) (a : Tag → ℚ)
    (h : ∑ t ∈ T, a t • profile t = 0)
    (hs : ∀ t ∈ T, t.2 = false) (i : Tag) (hi : i ∈ T) : a i = 0 := by
  let u : T → Exponent := fun t ↦ t.val.1
  have hu : Function.Injective u := fun t w h ↦ Subtype.ext (Prod.ext h
    ((hs _ t.property).trans (hs _ w.property).symm))
  have he (t : T) : normalized (u t).val = profile t.val := by
    rw [← Prod.eta t.val,hs _ t.property]
    rfl
  apply Fintype.linearIndependent_iff.mp (normalized_independent.comp _ hu)
    (fun t ↦ a t.val) _ ⟨i,hi⟩
  simp only [Function.comp_apply,he,← attach_eq_univ]
  exact (sum_attach T (fun t ↦ a t • profile t)).trans h

private theorem obstruction {i : Tag} (hs : 5 ≤ i.1.val ∨ i.2 = true)
    {A B : ℝ⟦X⟧} {R : ℝ} (hp : 0 < R) (h₁ : barrier i < R) (h₀ : R < height i)
    (ha : Converges R A) (hb : Converges R B) (hn : Normalized A) (c : ℝ) (hc : c ≠ 0) :
    C c * A * N i + B * D i ≠ 0 := by
  rcases i with ⟨r,_|_⟩
  · exact ordinary_obstruction (hs.resolve_right (by simp)) hp h₀ ha hb hn c hc
  · exact signed_obstruction r.property hp h₁ h₀ ha hb hn c hc

/-- Both logarithmic profiles together, with no ordering or gap hypothesis. -/
theorem joint : LinearIndependent ℚ profile := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  by_contra hai
  let T := s.filter fun j ↦ a j ≠ 0
  obtain ⟨m,hm,hmax⟩ := T.exists_max_image height ⟨i,mem_filter.mpr ⟨hi,hai⟩⟩
  have ham := (mem_filter.mp hm).2
  have he : ∑ j ∈ T,a j • profile j = 0 := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) ha
    intro j hj h
    have hz : a j = 0 := by_contra fun hn => h (mem_filter.mpr ⟨hj,hn⟩)
    rw [hz,zero_smul]
  by_cases h : ∀ t ∈ T, t.2 = false
  · exact ham (small_support _ _ he h _ hm)
  push Not at h
  obtain ⟨⟨u,b⟩,hu,hb⟩ := h
  have hb' : b = true := by cases b; exact (hb rfl).elim; rfl
  subst b
  have hm' : 5 ≤ m.1.val ∨ m.2 = true := by
    have hh := hmax _ hu
    have h := u.property
    rcases m with ⟨r,_|_⟩
    · left
      have he' := (alternating_leading_bounds (r:=u.val+1) (by omega)).1.trans_le hh
      change (2:ℝ)^(2*(u.val+1)-1) < 2^r.val at he'
      have := (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).lt_iff_lt.mp he'
      change 5 ≤ r.val
      omega
    · exact .inr rfl
  let U := insert (max (barrier m) 0) ((T.erase m).image height)
  have hu' : U.Nonempty := ⟨_,mem_insert_self _ _⟩
  have hlt : U.max' hu' < height m := by
    rcases mem_insert.mp (U.max'_mem hu') with h|h
    · rw [h]; exact threshold _
    obtain ⟨k,hk,he'⟩ := mem_image.mp h
    rw [←he']
    exact lt_of_le_of_ne (hmax _ (mem_of_mem_erase hk)) (height_injective.ne (mem_erase.mp hk).1)
  obtain ⟨R,hR,hR'⟩ := exists_between hlt
  obtain ⟨h₁,hp⟩ := max_lt_iff.mp ((U.le_max' _ (mem_insert_self _ _)).trans_lt hR)
  obtain ⟨A,hA,ha,hb⟩ := clear_lower a (T.erase m) hp (fun t ht ↦
    (U.le_max' _ (mem_insert_of_mem (mem_image_of_mem _ ht))).trans_lt hR)
  have hsum := congrArg (PowerSeries.map (Rat.castHom ℝ)) he
  simp only [map_sum,PowerSeries.smul_eq_C_mul,map_mul,map_C,Rat.coe_castHom,map_zero] at hsum
  rw [← add_sum_erase _ _ hm] at hsum
  apply obstruction hm' hp h₁ hR' ha hb hA (a m) (by exact_mod_cast ham)
  rw [← D_mul]
  simp only [PowerSeries.smul_eq_C_mul,toReal]
  linear_combination A * D m * hsum

end
end BinomialPowerSums.CompleteMixed
