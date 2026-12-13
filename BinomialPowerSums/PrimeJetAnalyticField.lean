import BinomialPowerSums.PrimeJetAnalyticOrder

/-! # Applying the analytic order test to formal quotients

After clearing powers of the denominator, each term can be evaluated
by the Cauchy product. This step uses only convergence of numerator
and denominator, even if the quotient has poles on the disk.
-/

namespace BinomialPowerSums.PrimeJet

open Filter Topology Finset Polynomial
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

abbrev analyticAlgebra : Algebra analyticRing (LaurentSeries ℂ) :=
  (emb.comp analyticRing.subtype).toAlgebra

attribute [local instance] analyticAlgebra

private theorem weighted_relation {z a b : ℂ} {f g : ℂ⟦X⟧}
    (hf : Value z f a) (hg : Value z g b) (hz : z ∈ Metric.ball (0:ℂ) diskRadius)
    (hb : b ≠ 0) (hgne : emb g ≠ 0) (P : Polynomial analyticRing)
    (hP : aeval (emb f / emb g) P = 0) :
    ∑ i ∈ P.support, localValue (P.coeff i) z * (a/b)^i = 0 := by
  let d := P.natDegree
  have aux {L : Type} [Field L] (A B C : L) (hB : B ≠ 0) (i : ℕ) (hi : i ≤ d) :
      C * (A/B)^i * B^d = (C * A^i) * B^(d-i) := by
    rw [div_pow, show B^d = B^i * B^(d-i) by rw [← pow_add, Nat.add_sub_of_le hi]]
    field_simp
  let u (i : ℕ) := ((P.coeff i).val * f^i) * g^(d-i)
  let v (i : ℕ) := (localValue (P.coeff i) z * a^i) * b^(d-i)
  have he : ∑ i ∈ P.support, u i = 0 := by
    apply emb_injective
    have he' := congrArg (fun w : LaurentSeries ℂ ↦ w * emb g^d) hP
    simp only [aeval_def,eval₂_eq_sum,Polynomial.sum,sum_mul,zero_mul] at he'
    rw [map_zero, map_sum, ← he']
    apply sum_congr rfl
    intro i hi
    simp only [u, map_mul, map_pow]
    exact (aux _ _ (emb (P.coeff i).val) hgne i (le_natDegree_of_ne_zero
      (mem_support_iff.mp hi))).symm
  have hpow {x : ℂ⟦X⟧} {w : ℂ} (hx : Value z x w) (n : ℕ) : Value z (x^n) (w^n) := by
    induction n with
    | zero => simpa using value_polynomial z 1
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx
  have hsum (s : Finset ℕ) : Value z (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simpa using value_polynomial z 0
    | insert i s hi ih =>
      have h : Value z (u i) (v i) :=
        ((analytic_value (P.coeff i) hz).mul (hpow hf i)).mul (hpow hg (d-i))
      unfold Value at *
      simpa only [sum_insert hi,map_add,add_mul] using h.add ih
  have hh := hsum P.support
  rw [he] at hh
  apply mul_right_cancel₀ (pow_ne_zero d hb)
  rw [sum_mul,zero_mul]
  refine Eq.trans ?_ (HasSum.unique hh (by simp [hasSum_zero]))
  exact sum_congr rfl fun i hi ↦ aux _ _ _ hb i (le_natDegree_of_ne_zero
    (mem_support_iff.mp hi))

theorem analytic_quotient (f g : ℂ⟦X⟧) (z u v : ℝ → ℂ) (c : ℂ)
    (hc : c ∈ Metric.ball (0:ℂ) diskRadius) (hgne : emb g ≠ 0)
    (hu : ∀ᶠ t in atTop, Value (z t) f (u t))
    (hv : ∀ᶠ t in atTop, Value (z t) g (v t))
    (hz : Tendsto z atTop (𝓝 c))
    (hne : ∀ᶠ t in atTop, z t ≠ c ∧ u t ≠ 0 ∧ v t ≠ 0)
    (hw : Tendsto (fun t ↦ (u t / v t)⁻¹) atTop (𝓝 0))
    (hs : ∀ i : ℕ, Tendsto (fun t ↦ (z t - c)*(u t / v t)^i) atTop (𝓝 0)) :
    Transcendental analyticRing (emb f / emb g) := by
  rintro ⟨P,hn,hP⟩
  apply no_analytic_relation P.support P.coeff (support_nonempty.mpr hn)
    (fun _ hi ↦ mem_support_iff.mp hi) z (fun t ↦ u t / v t) c hc hz _ hw hs
  · filter_upwards [hu,hv,hne,hz.eventually (Metric.isOpen_ball.eventually_mem hc)]
      with t ht ht' hn' hz'
    exact weighted_relation ht ht' hz' hn'.2.2 hgne P hP
  · filter_upwards [hne] with t h
    exact ⟨h.1,div_ne_zero h.2.1 h.2.2⟩

/-- Every derivative of every ordinary seed through exponent four. -/
def outerRows : Set (LaurentSeries ℂ) :=
  {y | ∃ r, 0 < r ∧ r ≤ 4 ∧ ∃ d, CompanionJets.jet (fun n ↦ (ordinary r n : ℚ)) d = y}

theorem over_outer {x : LaurentSeries ℂ} (h : Transcendental analyticRing x) :
    Transcendental (field outerRows) x := by
  let E := field outerRows
  let C := Subalgebra.algebraicClosure analyticRing (LaurentSeries ℂ)
  have he (s : ℂ⟦X⟧) (hs : s ∈ analyticRing) : emb s ∈ C :=
    isAlgebraic_algebraMap (A := LaurentSeries ℂ) (⟨s,hs⟩ : analyticRing)
  have hp (p : Polynomial ℂ) :
      algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (algebraMap _ _ p) ∈ C := by
    change ((p : RatFunc ℂ) : LaurentSeries ℂ) ∈ C
    rw [← RatFunc.coe_coe]
    exact he _ (polynomial_analytic p)
  have hc : ∀ y ∈ E, y ∈ C := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨r,hr,hr',d,rfl⟩ := hy
      have hmk : PowerSeries.mk (fun n ↦ ((ordinary r n : ℚ) : ℂ)) =
          PowerSeries.mk (fun n ↦ (ordinary r n : ℂ)) := by ext n; simp
      rw [CompanionJets.jet, hmk]
      exact he _ (ordinary_derivatives_analytic hr hr' d)
    | algebraMap a =>
      induction a using RatFunc.induction_on with
      | f p q _ =>
        rw [map_div₀, div_eq_mul_inv]
        exact C.mul_mem (hp p) (IsAlgebraic.inv (hp q))
    | add x y _ _ hx hy => exact C.add_mem hx hy
    | mul x y _ _ hx hy => exact C.mul_mem hx hy
    | inv x _ hx => exact IsAlgebraic.inv hx
  let e : E →+* C := (algebraMap E (LaurentSeries ℂ)).codRestrict C (fun z ↦ hc _ z.property)
  exact (h.extendScalars C).of_ringHom_of_comp_eq e (RingHom.id (LaurentSeries ℂ))
    e.injective rfl

end
end BinomialPowerSums.PrimeJet
