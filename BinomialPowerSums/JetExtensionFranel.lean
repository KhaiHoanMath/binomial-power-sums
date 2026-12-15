import BinomialPowerSums.JetExtensionTower
import BinomialPowerSums.TripleTheorem

/-!
# Adjoining the positive cubic companion

The weighted Wronskian is a primitive of the cubic seed. Dividing the
secondary solution by the seed gives one further primitive. The resulting
support theorem applies to all derivatives, with no restriction on the
other fixed coefficients.
-/

namespace BinomialPowerSums.JetExtension

open PowerSeries PrimeJet Companions CompanionJets Franel
open FifthComplex (K L)
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter FifthCompanionField.baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 16000

local instance franelSupportCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance franelSupportDiffL : Differential L := ⟨laurentD⟩

private abbrev y : L := emb (liftQ primarySeries)
private abbrev z : L := emb (liftQ secondarySeries)
private abbrev w : L := emb (liftQ PrimeJet.W)
private abbrev A : L := emb (liftQ (X * parameterPolynomial))

private theorem cast_deriv (u : ℚ⟦X⟧) :
    (emb (liftQ u))′ = emb (liftQ (derivative ℚ u)) := by
  change laurentD _ = _
  rw [deriv_emb]
  congr 1
  ext n
  simp [coeff_derivative]

private theorem primary_eq : y = cubic 0 := by
  change emb (liftQ primarySeries) = series (ordinaryCompanion 3 0)
  unfold series
  apply congrArg emb
  ext n
  simp [primarySeries]

private theorem primary_ne : y ≠ 0 := by
  apply (map_ne_zero_iff _ emb_injective).mpr
  intro h
  have hh := congrArg (coeff 0) h
  simp [primarySeries] at hh

abbrev positive (d : ℕ) : L := jet (ordinaryCompanion 3 1) d

private theorem positive_eq : positive 0 = 12 * z := by
  have hc : mk (ordinaryCompanion 3 1) = 12 * secondarySeries := by
    rw [show (12 : ℚ⟦X⟧) = C 12 from (map_ofNat (C : ℚ →+* ℚ⟦X⟧) 12).symm]
    ext n
    rw [coeff_C_mul,secondarySeries,coeff_mk,coeff_mk,secondary]
    ring
  rw [positive,← lift_derivatives,Function.iterate_zero_apply,hc]
  change emb (liftQ (12 * secondarySeries)) = _
  rw [map_mul,map_ofNat,map_mul,map_ofNat]

private theorem A_map : A = algebraMap K L
    (RatFunc.X * ((1 + RatFunc.X) * (1 - 8 * RatFunc.X))) := by
  have hx : algebraMap K L RatFunc.X = emb X := by
    rw [← RatFunc.algebraMap_X]
    change (((Polynomial.X : Polynomial ℂ) : K) : L) = _
    rw [← RatFunc.coe_coe,Polynomial.coe_X]
    rfl
  have h : liftQ X = X := by simp [liftQ]
  simp only [A,parameterPolynomial,map_mul,map_add,map_sub,map_one,map_ofNat,h,hx]

private theorem A_ne : A ≠ 0 := by
  apply (map_ne_zero_iff _ emb_injective).mpr
  have h : liftQ X = X := by simp [liftQ]
  rw [map_mul,h]
  apply mul_ne_zero X_ne_zero
  intro he
  have hh := congrArg constantCoeff he
  simp [parameterPolynomial,h] at hh

private theorem deriv_w : w′ = y := by
  rw [w,cast_deriv,deriv_W]

private theorem deriv_quotient : (z/y)′ = w / (A * y^2) := by
  have he : w = y * (A * z′) - z * (A * y′) := by
    rw [z,y,cast_deriv,cast_deriv,w,PrimeJet.W]
    simp only [map_sub,map_mul,A]
  rw [he,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul]
  have hy := primary_ne
  have ha := A_ne
  field_simp
  ring

variable {B : Type} [Field B] [Algebra K B] [Differential B]
  {f : FifthCompanionField.Extension →ₐ[K] B} {s : Set L}

theorem Controlled.franel
    (ι : L →ₐ[K] B) (hi : ∀ a, ι a′ = (ι a)′)
    (hc : ∀ x : B, x′ = 0 → ∃ c : ℂ, x = algebraMap K B (algebraMap ℂ K c))
    (h : Controlled f (ι '' s)) (hy : cubic 0 ∈ s) :
    Controlled f (ι '' (s ∪ Set.range positive)) := by
  have hy' : ι y ∈ ι '' s := ⟨y,primary_eq.symm ▸ hy,rfl⟩
  have hW := h.primitive hc (ι w) (by rw [← hi,deriv_w]; exact hy')
  let T := IntermediateField.adjoin K (insert (ι w) (ι '' s))
  have hY : ι y ∈ T := IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ hy')
  have hA : ι A ∈ T := by
    rw [A_map,ι.commutes]
    exact T.algebraMap_mem _
  have hZ : (ι (z/y))′ ∈ T := by
    rw [← hi,deriv_quotient,map_div₀,map_mul,map_pow]
    exact T.div_mem (IntermediateField.subset_adjoin K _ (Set.mem_insert _ _))
      (T.mul_mem hA (pow_mem hY 2))
  have hQ := hW.adjoin.primitive hc (ι (z/y)) hZ
  let U := IntermediateField.adjoin K (insert (ι (z/y)) (T : Set B))
  have hU : ι (positive 0) ∈ U := by
    have h1 : ι (z/y) ∈ U := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
    have h2 : ι y ∈ U := IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ hY)
    have h3 := U.mul_mem h1 h2
    rw [← map_mul,div_mul_cancel₀ _ primary_ne] at h3
    rw [positive_eq,map_mul,map_ofNat]
    exact U.mul_mem (U.natCast_mem 12) h3
  apply hQ.adjoin.derivatives.mono
  rintro _ ⟨a,ha,rfl⟩
  rcases ha with ha|⟨n,rfl⟩
  · have ht : ι a ∈ T := IntermediateField.subset_adjoin K _
      (Set.mem_insert_of_mem _ (Set.mem_image_of_mem ι ha))
    exact ⟨ι a,IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ht),0,rfl⟩
  · refine ⟨ι (positive 0),hU,n,?_⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,← hi]
      exact congrArg ι (laurentD_jet _ _)

end
end BinomialPowerSums.JetExtension
