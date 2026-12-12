import BinomialPowerSums.PrimeJetDixonQuotient
import BinomialPowerSums.PrimeJetFranelJets
import BinomialPowerSums.DixonEllipticPeriod
import BinomialPowerSums.CompanionJetsGlobal

/-! # The alternating cubic case of Theorem 12.1

The Dixon elliptic period satisfies the self-adjoint Picard–Fuchs equation
`(X (1 - 27 X) y')' = 6 y`. Boundary growth and the residue obstruction
give algebraic independence of `y, y'`. The same equation shows that they
generate the entire field of derivatives.
-/

namespace BinomialPowerSums.PrimeJet.Dixon

open PowerSeries CompanionJets
open scoped PowerSeries LaurentSeries RatFunc IntermediateField.algebraAdjoinAdjoin
noncomputable section

def parameter : ℂ⟦X⟧ := 1 - 27 * X

private def varX := ((Polynomial.X : Polynomial ℂ) : RatFunc ℂ)
private def A := varX * (1 - 27 * varX)
private abbrev incl := algebraMap (RatFunc ℂ) (LaurentSeries ℂ)

private theorem varX_map : incl varX = emb X := by
  change (((Polynomial.X : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ) = _
  rw [← RatFunc.coe_coe, Polynomial.coe_X]
  rfl

private theorem A_map : incl A = emb (X * parameter) := by
  simp only [A, parameter, map_mul, map_sub, map_one, map_ofNat, varX_map]

theorem cubic_nonzero : emb cubic ≠ 0 := by
  apply (map_ne_zero_iff _ emb_injective).mpr
  intro h
  have hh := congrArg (coeff 0) h
  simp [cubic] at hh

private theorem A_nonzero : incl A ≠ 0 := by
  rw [A_map]
  apply (map_ne_zero_iff _ emb_injective).mpr
  apply mul_ne_zero X_ne_zero
  intro h
  have hh := congrArg constantCoeff h
  simp [parameter] at hh

private theorem lift_deriv (f : ℚ⟦X⟧) :
    liftQ (derivative ℚ f) = derivative ℂ (liftQ f) := by
  ext n
  simp [coeff_derivative]

theorem cubic_self_adjoint :
    laurentD (incl A * laurentD (emb cubic)) = 6 * emb cubic := by
  have he : liftQ (mk fun n ↦ (alternating 3 n : ℚ)) = cubic := by
    ext n
    simp [cubic]
  have hx : liftQ X = X := by simp [liftQ]
  have hp := DixonElliptic.periodKernel_picardFuchs
  rw [DixonElliptic.diagonal_periodKernel, DixonElliptic.picardFuchs] at hp
  have h := congrArg liftQ hp
  simp only [lift_deriv, map_mul, map_add, map_sub, map_one, map_ofNat, hx, he, map_zero] at h
  rw [A_map, ← map_ofNat emb 6, deriv_emb, ← map_mul, deriv_emb, ← map_mul]
  apply congrArg emb
  have hd : derivative ℂ 27 = 0 := by
    rw [show (27 : ℂ⟦X⟧) = C 27 by rw [map_ofNat], derivative_C]
  simp only [parameter, Derivation.leibniz, smul_eq_mul, derivative_X,
    map_sub, Derivation.map_one_eq_zero, hd]
  linear_combination h

def T := incl A * laurentD (emb cubic) / emb cubic

private theorem jet_zero :
    jet (fun n ↦ (alternating 3 n : ℚ)) 0 = emb cubic := by
  have he : (mk fun n ↦ ((alternating 3 n : ℚ) : ℂ)) = cubic := by
    ext n
    simp [cubic]
  simp only [jet, he, Function.iterate_zero_apply]
  rfl

attribute [local instance 2000] Ring.toIntAlgebra

section

variable {K : Type} [Field K] [CharZero K] [Algebra K (LaurentSeries ℂ)]

omit [CharZero K] in
private theorem T_transcendental (x : K) (hx : algebraMap K (LaurentSeries ℂ) x = incl varX)
    (hq : Transcendental K (emb cubic / emb regularized)) : Transcendental K T := by
  have he : T * (emb cubic / emb regularized) = incl varX := by
    rw [T, A_map, deriv_emb, varX_map]
    have hr : emb regularized ≠ 0 := regularized_ne_zero
    have h₁ := cubic_nonzero
    field_simp
    simp only [regularized, parameter, map_mul]
    ring
  have hprod : incl varX ≠ 0 := by
    rw [varX_map]
    exact (map_ne_zero_iff _ emb_injective).mpr X_ne_zero
  have ht : T ≠ 0 := left_ne_zero_of_mul (he ▸ hprod)
  intro h
  apply hq
  rw [show emb cubic / emb regularized = T⁻¹ * algebraMap K (LaurentSeries ℂ) x by
    rw [hx, ← he, inv_mul_cancel_left₀ ht]]
  exact h.inv.mul (isAlgebraic_algebraMap _)

private theorem over_riccati (hK : StableBase K laurentD) (a : K)
    (ha : algebraMap K (LaurentSeries ℂ) a = incl A) (ht : Transcendental K T) :
    Transcendental (IntermediateField.adjoin K {T}) (emb cubic) := by
  have hA := A_nonzero
  have hy := cubic_nonzero
  let ι := algebraMap K (LaurentSeries ℂ)
  have he : laurentD (emb cubic) = ι a⁻¹ * T * emb cubic := by
    rw [T, map_inv₀, ha]
    field_simp
  have hr : laurentD T = ι 6 - ι a⁻¹ * T^2 := by
    unfold T
    rw [laurentD.leibniz_div, cubic_self_adjoint, map_inv₀, ha, map_ofNat]
    simp only [smul_eq_mul]
    field_simp
  intro halg
  obtain ⟨r,h⟩ := riccati_primitive laurentD hK a⁻¹ 6 hy ht he hr halg
  apply no_primitive (parameter * cubic^2) (by simp [parameter,cubic]) r
  rw [h, map_inv₀, ha, map_mul, map_pow]
  rw [A_map, map_mul] at hA ⊢
  obtain ⟨hx,hp⟩ := mul_ne_zero_iff.mp hA
  field_simp

private theorem initial_jets (hK : StableBase K laurentD) (a x : K)
    (ha : algebraMap K (LaurentSeries ℂ) a = incl A)
    (hx : algebraMap K (LaurentSeries ℂ) x = incl varX)
    (hq : Transcendental K (emb cubic / emb regularized)) :
    AlgebraicIndependent K (fun i : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) i.val) := by
  have ht := T_transcendental x hx hq
  apply pair_independent _ a T ht
  · simp only [Fin.val_one, Fin.val_zero]
    rw [← laurentD_jet _ 0, jet_zero, ha]
    rfl
  · rw [Fin.val_zero, jet_zero]
    exact over_riccati hK a ha ht

end

/-- Relative version over any differential intermediate field where the
regularized quotient is transcendental. -/
theorem cubic_initial_jets_over (E : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ))
    (hE : StableBase E laurentD)
    (ht : Transcendental E ((cubic : LaurentSeries ℂ) / (regularized : LaurentSeries ℂ))) :
    AlgebraicIndependent E (fun i : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) i.val) :=
  initial_jets hE ⟨_, E.algebraMap_mem A⟩ ⟨_, E.algebraMap_mem varX⟩ rfl rfl ht

theorem cubic_over_riccati :
    Transcendental (IntermediateField.adjoin (RatFunc ℂ) {T}) (emb cubic) :=
  over_riccati stable_ratfunc A rfl (T_transcendental varX rfl cubic_quotient_transcendental)

/-- The two prescribed derivatives of the Dixon seed are independent. -/
theorem cubic_initial_jets :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) i.val) :=
  initial_jets stable_ratfunc A varX rfl rfl cubic_quotient_transcendental

/-- Every derivative of the Dixon seed belongs to the field of its
first two jets. -/
theorem cubic_derivative_field :
    IntermediateField.adjoin (RatFunc ℂ)
      (Set.range (jet (fun n ↦ (alternating 3 n : ℚ)))) =
    IntermediateField.adjoin (RatFunc ℂ)
      (Set.range (fun i : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) i.val)) := by
  let y := jet (fun n ↦ (alternating 3 n : ℚ))
  let S := Set.range (fun i : Fin 2 ↦ y i.val)
  let E := IntermediateField.adjoin (RatFunc ℂ) S
  have h0 : y 0 ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_range_self (0 : Fin 2))
  have h1 : y 1 ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_range_self (1 : Fin 2))
  have hy (n : ℕ) : laurentD (y n) = y (n+1) := laurentD_jet _ n
  have h2 : y 2 ∈ E := by
    have he := cubic_self_adjoint
    rw [← jet_zero] at he
    change laurentD (incl A * laurentD (y 0)) = 6 * y 0 at he
    rw [hy, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hy] at he
    obtain ⟨b,hb⟩ := stable_ratfunc A
    have hA := E.algebraMap_mem A
    have hd : laurentD (incl A) ∈ E := hb.symm ▸ E.algebraMap_mem b
    have h6 : (6 : LaurentSeries ℂ) ∈ E := by simp
    have hm := E.sub_mem (E.mul_mem h6 h0) (E.mul_mem h1 hd)
    rw [← he, add_sub_cancel_right] at hm
    simpa only [inv_mul_cancel_left₀ A_nonzero] using E.mul_mem (E.inv_mem hA) hm
  have hs : ∀ a ∈ S, laurentD a ∈ E := by
    rintro _ ⟨i,rfl⟩
    rw [hy]
    fin_cases i
    · exact h1
    · exact h2
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩))
  rintro _ ⟨n,rfl⟩
  change y n ∈ E
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [← hy]
    exact deriv_adjoin_mem laurentD stable_ratfunc (le_refl E) hs ih

private abbrev labels : Set Label := {Label.alternating 0}

private def single : CompanionIndex labels := ⟨⟨Label.alternating 0,rfl⟩,⟨0,by decide⟩⟩

private theorem single_eq (i : CompanionIndex labels) : i = single := by
  obtain ⟨⟨f,hf⟩,j⟩ := i
  change f = Label.alternating 0 at hf
  subst f
  change Fin 1 at j
  fin_cases j
  rfl

private theorem single_derivatives :
    derivatives single = jet (fun n ↦ (alternating 3 n : ℚ)) := by
  change jet (Companions.alternatingCompanion 3 0) = _
  rw [show Companions.alternatingCompanion 3 0 = (fun n ↦ (alternating 3 n : ℚ)) by ext n; simp]

private def pairIndex : Fin 2 ≃ JetIndex labels :=
  Equiv.ofBijective (fun i ↦ ⟨single,i⟩) (by
    constructor
    · intro i j h
      exact Fin.ext (congrArg (fun z : JetIndex labels ↦ z.2.val) h)
    · rintro ⟨i,j⟩
      obtain rfl := single_eq i
      exact ⟨j,rfl⟩)

private theorem pairIndex_value :
    ((jetField labels).val ∘ jetTuple labels) ∘ pairIndex =
      (fun i : Fin 2 ↦ jet (fun n ↦ (alternating 3 n : ℚ)) i.val) := by
  funext i
  change derivatives single i.val = _
  rw [single_derivatives]

/-- The prescribed tuple generates the field of all derivatives, even
without taking an algebraic extension. -/
theorem cubic_generates :
    IntermediateField.adjoin (RatFunc ℂ) (Set.range (jetTuple {Label.alternating 0})) = ⊤ := by
  apply IntermediateField.lift_injective (jetField labels)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  change IntermediateField.adjoin (RatFunc ℂ)
    (Set.range ((jetField labels).val ∘ jetTuple labels)) = jetField labels
  rw [← pairIndex.surjective.range_comp _, pairIndex_value, ← cubic_derivative_field]
  apply congrArg (IntermediateField.adjoin (RatFunc ℂ))
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨single, Set.mem_univ _, n, by rw [single_derivatives]⟩
  · rintro ⟨i,-,n,rfl⟩
    rw [single_eq i, single_derivatives]
    exact Set.mem_range_self n

/-- Theorem 12.1 for the singleton alternating cubic label. -/
theorem cubic_transcendence_basis :
    IsTranscendenceBasis (RatFunc ℂ) (jetTuple {Label.alternating 0}) := by
  have hi : AlgebraicIndependent (RatFunc ℂ) (jetTuple labels) := by
    apply AlgebraicIndependent.of_comp (jetField labels).val
    have hj := cubic_initial_jets
    rw [← pairIndex_value] at hj
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
      hj.comp pairIndex.symm pairIndex.symm.injective
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hm : x ∈ IntermediateField.adjoin (RatFunc ℂ) (Set.range (jetTuple labels)) := by
    rw [cubic_generates]
    exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (A := jetField labels)
    (⟨x,hm⟩ : IntermediateField.adjoin (RatFunc ℂ) (Set.range (jetTuple labels)))

/-- The full differential field of the alternating cubic contributes
exactly two to the transcendence degree. -/
theorem cubic_singleton_trdeg :
    Algebra.trdeg (RatFunc ℂ) (jetField {Label.alternating 0}) = 2 := by
  rw [← cubic_transcendence_basis.cardinalMk_eq_trdeg, ← Cardinal.mk_congr pairIndex]
  norm_num

end
end BinomialPowerSums.PrimeJet.Dixon
