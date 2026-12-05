import BinomialPowerSums.PeriodTranscendentalSpecialization
import BinomialPowerSums.TorusResidue

/-! # Parameter derivatives of a full period representative

The polynomial that accounts for a finite initial change is differentiated
along with the period integrals. The identity is local at every point of the
disk of regularity, including the origin.
-/

namespace BinomialPowerSums.HarmonicPeriods

open Finset Filter
open scoped Topology

noncomputable section

/-- The actual ordinary generating function of the chosen rational sequence. -/
def representativeSeries (u : ℕ → ℚ) (z : ℂ) : ℂ := ∑' n, (u n : ℂ) * z ^ n

/-- The (n)-th derivative of the polynomial correction plus the finite
linear combination of (n)-th block derivatives. -/
def representativeBlockJet {q : ℕ} (s : ℕ) (b : Fin q → ℚ)
    (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e)
    (p : Polynomial ℚ) (n : ℕ) (z : ℂ) : ℂ :=
  Polynomial.aeval z ((Polynomial.derivative^[n]) p) +
    ∑ j, (b j : ℂ) * ∑ e ∈ (P j).support, (((P j).coeff e : ℚ) : ℂ) *
      iteratedDeriv n (blockIntegral s (A j e) (B j e)) z

/-- Each displayed jet has the next displayed jet as its derivative at a
point where all the finitely many denominators are regular on their chains. -/
theorem hasDerivAt_representativeBlockJet {q s : ℕ} (b : Fin q → ℚ)
    (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ)
    (n : ℕ) {z : ℂ}
    (hr : ∀ j, ∀ e ∈ (P j).support, ∀ x, OnBlockChain x →
      evaluateOnChain s e (B j e) z x ≠ 0) :
    HasDerivAt (representativeBlockJet s b P A B p n)
      (representativeBlockJet s b P A B p (n+1) z) z := by
  unfold representativeBlockJet
  rw [Function.iterate_succ_apply']
  apply HasDerivAt.add (((Polynomial.derivative^[n]) p).hasDerivAt_aeval z)
  exact HasDerivAt.fun_sum fun j _ ↦
    (HasDerivAt.fun_sum fun e he ↦
      (hasDerivAt_periodJet s (A j e) (B j e) n (hr j e he)).const_mul (((P j).coeff e : ℚ) : ℂ)
      ).const_mul (b j : ℂ)

/-- Explicit witnesses for a period expansion determine every derivative of
the actual generating function at every point of the same open disk. -/
theorem iteratedDeriv_representativeSeries {q s : ℕ} (b : Fin q → ℚ) (u : ℕ → ℚ)
    (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ)
    (growth : ℝ)
    (h : ∀ z : ℂ, growth * ‖z‖ < 1 →
      (∀ j, ∀ e ∈ (P j).support, ∀ x, OnBlockChain x → evaluateOnChain s e (B j e) z x ≠ 0) ∧
      HasSum (fun n : ℕ ↦ (u n : ℂ) * z^n)
        (Polynomial.aeval z p + ∑ j, (b j : ℂ) * ∑ e ∈ (P j).support,
          (((P j).coeff e : ℚ) : ℂ) * blockIntegral s (A j e) (B j e) z))
    (n : ℕ) {z : ℂ} (hz : growth * ‖z‖ < 1) :
    iteratedDeriv n (representativeSeries u) z = representativeBlockJet s b P A B p n z := by
  induction n generalizing z with
  | zero =>
    simpa only [iteratedDeriv_zero, representativeBlockJet, Function.iterate_zero_apply,
      representativeSeries] using (h z hz).2.tsum_eq
  | succ n ih =>
    have hneigh : ∀ᶠ t in 𝓝 z, growth * ‖t‖ < 1 :=
      (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds hz
    have heq : iteratedDeriv n (representativeSeries u) =ᶠ[𝓝 z] representativeBlockJet s b P A B p n :=
      hneigh.mono fun _ ht ↦ ih ht
    rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_representativeBlockJet b P A B p n (h z hz).1).deriv]

/-- A full period representation supplies one set of witnesses simultaneously
for the original generating function and all of its derivatives. -/
theorem HasOriginalVariablePeriodsOn.representative_jets {q s : ℕ} {b : Fin q → ℚ}
    {u : ℕ → ℚ} {growth : ℝ} (h : HasOriginalVariablePeriodsOn s b u growth) :
    ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
      (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ),
      (∀ j, ∀ e ∈ (P j).support, (∑ i : Block e, (i.1.val.2+1)) = 2*j.val) ∧
      ∀ z : ℂ, growth * ‖z‖ < 1 →
        (∀ j, ∀ e ∈ (P j).support, ∀ x, OnBlockChain x → evaluateOnChain s e (B j e) z x ≠ 0) ∧
        ∀ n, iteratedDeriv n (representativeSeries u) z = representativeBlockJet s b P A B p n z := by
  obtain ⟨P,A,B,p,hd,H⟩ := h
  exact ⟨P,A,B,p,hd,fun z hz ↦ ⟨(H z hz).1,fun n ↦ iteratedDeriv_representativeSeries b u P A B p growth H n hz⟩⟩

open PeriodSubquotient RelativePeriodAlgebra
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

/-- Rational differential operators evaluated on the actual generating function. -/
def representativeJetMap (u : ℕ → ℚ) (z₀ : ℂ) :
    (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] Germ (𝓝[≠] z₀) ℂ :=
  jetMap z₀ fun n ↦ iteratedDeriv n (representativeSeries u)

private def coefficientGermLinear (z₀ : ℂ) : RatFunc ℚ →ₗ[RatFunc ℚ] Germ (𝓝[≠] z₀) ℂ where
  toFun := rationalCoefficientGerm z₀
  map_add' := (rationalCoefficientGerm z₀).map_add
  map_smul' := (rationalCoefficientGerm z₀).map_mul

private theorem scalar_iterate_polynomial (p : Polynomial ℚ) (n : ℕ) :
    (TorusResidue.scalarConnection (K := RatFunc ℚ)).deriv^[n] (algebraMap _ (RatFunc ℚ) p) =
      algebraMap _ _ ((Polynomial.derivative^[n]) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact rationalParameter_algebraMap _

private theorem germ_rational_weight (z₀ : ℂ) (c : ℚ) (g : ℂ → ℂ) :
    (Germ.coeRingHom (𝓝[≠] z₀) (R := ℂ)) (fun z ↦ (c : ℂ) * g z) =
      (c : RatFunc ℚ) • (Germ.coeRingHom (𝓝[≠] z₀) g : Germ (𝓝[≠] z₀) ℂ) := by
  let T := Germ.coeRingHom (𝓝[≠] z₀) (R := ℂ)
  change T ((fun _ : ℂ ↦ (c : ℂ)) * g) = rationalCoefficientGerm z₀ (c : RatFunc ℚ) * T g
  rw [map_mul]
  apply congrArg (· * T g)
  apply Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro z
  change (c : ℂ) = rationalParameterValue z (c : RatFunc ℚ)
  have hc : RatFunc.C c = (c : RatFunc ℚ) := by simp
  rw [← hc, rationalParameterValue, RatFunc.eval_C]
  rfl

private theorem germ_sum {ι : Type*} (z₀ : ℂ) (S : Finset ι) (f : ι → ℂ → ℂ) :
    Germ.coeRingHom (𝓝[≠] z₀) (fun z ↦ ∑ i ∈ S, f i z) =
      ∑ i ∈ S, Germ.coeRingHom (𝓝[≠] z₀) (f i) := by
  rw [← map_sum]
  apply congrArg _
  exact funext fun z ↦ (Finset.sum_apply z S f).symm

section FullRepresentative

variable {q s : ℕ} (b : Fin q → ℚ) (u : ℕ → ℚ) (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
  (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ)
  (growth : ℝ)
  (hjets : ∀ z : ℂ, growth*‖z‖ < 1 →
    (∀ j, ∀ e ∈ (P j).support, ∀ x, OnBlockChain x → evaluateOnChain s e (B j e) z x ≠ 0) ∧
    ∀ n, iteratedDeriv n (representativeSeries u) z = representativeBlockJet s b P A B p n z)
  {z₀ : ℂ} (hz₀ : growth * ‖z₀‖ < 1)

include hjets hz₀ in
private theorem representative_germ_on_generator (n : ℕ) :
    (Germ.ofFun (iteratedDeriv n (representativeSeries u)) : Germ (𝓝[≠] z₀) ℂ) =
      rationalCoefficientGerm z₀ ((TorusResidue.scalarConnection (K := RatFunc ℚ)).deriv^[n]
        (algebraMap _ (RatFunc ℚ) p)) +
      ∑ j, (b j : RatFunc ℚ) • ∑ e ∈ (P j).support, (((P j).coeff e : ℚ) : RatFunc ℚ) •
        (Germ.ofFun (iteratedDeriv n (blockIntegral s (A j e) (B j e))) : Germ (𝓝[≠] z₀) ℂ) := by
  let T := Germ.coeRingHom (𝓝[≠] z₀) (R := ℂ)
  have heq : (Germ.ofFun (iteratedDeriv n (representativeSeries u)) : Germ (𝓝[≠] z₀) ℂ) =
      T (representativeBlockJet s b P A B p n) := by
    apply Germ.coe_eq.mpr
    have hn : ∀ᶠ z in 𝓝 z₀, growth * ‖z‖ < 1 :=
      (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds hz₀
    exact (hn.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ (hjets z hz).2 n
  rw [heq, scalar_iterate_polynomial]
  change T ((fun z ↦ Polynomial.aeval z ((Polynomial.derivative^[n]) p)) + _) = _
  rw [map_add]
  congr 1
  · apply Germ.coe_eq.mpr
    refine .of_forall fun z ↦ ?_
    change Polynomial.aeval z _ = rationalParameterValue z (algebraMap _ (RatFunc ℚ) _)
    simp [rationalParameterValue, Polynomial.aeval_def]
  · dsimp only [T]
    rw [germ_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [germ_rational_weight, germ_sum]
    apply congrArg ((b j : RatFunc ℚ) • ·)
    apply Finset.sum_congr rfl
    intro e _
    exact germ_rational_weight z₀ _ _

include hjets hz₀ in
/-- A rational differential operator applied to the full representative
is the sum of its action on the polynomial correction and on the period
blocks, with the same rational coefficients as the original series. -/
theorem representativeJetMap_apply_pairing (a : ℕ →₀ RatFunc ℚ) :
    representativeJetMap u z₀ a =
      rationalCoefficientGerm z₀ (classJetMap TorusResidue.scalarConnection
        (algebraMap _ (RatFunc ℚ) p) a) +
      ∑ j, (b j : RatFunc ℚ) • ∑ e ∈ (P j).support, (((P j).coeff e : ℚ) : RatFunc ℚ) •
        periodJetMap s (A j e) (B j e) z₀ a := by
  let F := (coefficientGermLinear z₀).comp (classJetMap TorusResidue.scalarConnection
    (algebraMap _ (RatFunc ℚ) p)) + ∑ j, (b j : RatFunc ℚ) • ∑ e ∈ (P j).support,
      (((P j).coeff e : ℚ) : RatFunc ℚ) • periodJetMap s (A j e) (B j e) z₀
  have hF : representativeJetMap u z₀ = F := by
    apply Finsupp.lhom_ext
    intro n c
    have h1 : representativeJetMap u z₀ (Finsupp.single n 1) = F (Finsupp.single n 1) := by
      simpa only [F, representativeJetMap, periodJetMap, jetMap, classJetMap, Finsupp.linearCombination_single,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, one_smul,
        coefficientGermLinear, LinearMap.coe_mk, AddHom.coe_mk] using
        representative_germ_on_generator b u P A B p growth hjets hz₀ n
    rw [show Finsupp.single n c = c • Finsupp.single n 1 by simp, map_smul, map_smul, h1]
  simpa only [F, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, coefficientGermLinear, LinearMap.coe_mk, AddHom.coe_mk] using LinearMap.congr_fun hF a

include hjets hz₀ in
/-- Relations between the genuine jets of the series stay relations after
differentiating the rational differential operator. -/
theorem ker_representativeJetMap_stable (a : ℕ →₀ RatFunc ℚ)
    (ha : a ∈ LinearMap.ker (representativeJetMap u z₀)) :
    operatorConnection.deriv a ∈ LinearMap.ker (representativeJetMap u z₀) := by
  apply jet_kernel_stable (fun _ : Unit ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    (fun _ ht ↦ ht ()) z₀ (fun n ↦ iteratedDeriv n (representativeSeries u)) _ a ha
  have hnb {t : ℂ} (ht : growth * ‖t‖ < 1) : ∀ᶠ z in 𝓝 t, growth * ‖z‖ < 1 :=
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds ht
  filter_upwards [(hnb hz₀).filter_mono (nhdsWithin_le_nhds (s := ({z₀} : Set ℂ)ᶜ))] with z hz
  intro n _
  have hEq : iteratedDeriv n (representativeSeries u) =ᶠ[𝓝 z] representativeBlockJet s b P A B p n :=
    (hnb hz).mono fun t ht ↦ (hjets t ht).2 n
  change HasDerivAt (iteratedDeriv n (representativeSeries u)) (iteratedDeriv (n+1) (representativeSeries u) z) z
  rw [(hjets z hz).2 (n+1)]
  exact (hasDerivAt_representativeBlockJet b P A B p n (hjets z hz).1).congr_of_eventuallyEq hEq

end FullRepresentative
end
end BinomialPowerSums.HarmonicPeriods
