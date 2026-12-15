import BinomialPowerSums.CompanionBlocksDirections
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Arbitrary reference pairs for the ordinary harmonic family

For distinct references p < q subtract the affine interpolant through
the responses at p and q. Every remaining exponent still contributes
an independent velocity. Linear functionals interpolating two prescribed
zero values allow the cubic and quartic exponents on either side.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ

open CoincidentConvexity

def gap (p q : ℕ) : ℚ := (q : ℚ)-p

theorem gap_ne {p q : ℕ} (hpq : p < q) : gap p q ≠ 0 :=
  (sub_pos.mpr (show (p : ℚ)<q by exact_mod_cast hpq)).ne'

def velocity (p q : ℕ) : ℚ⟦X⟧ :=
  HarmonicDigits.normalized q-HarmonicDigits.normalized p

def slope (p q r : ℕ) : ℚ := gap p r/gap p q

def remainder (p q r : ℕ) : ℚ⟦X⟧ :=
  affineHarmonic r-affineHarmonic p-slope p q r • (affineHarmonic q-affineHarmonic p)

theorem remainder_eq (p q r : ℕ) (hpq : p < q) :
    remainder p q r = velocity p r-C (slope p q r)*velocity p q := by
  have hv (s : ℕ) : velocity p s =
      affineHarmonic s-affineHarmonic p+C (gap p s)*HarmonicDigits.a := by
    simp only [velocity,gap,affineHarmonic,HarmonicDigits.a,map_sub,map_natCast,map_ofNat]
    ring
  have hc : C (slope p q r)*C (gap p q) = C (gap p r) := by
    rw [← map_mul,slope,div_mul_cancel₀ _ (gap_ne hpq)]
  rw [remainder,PowerSeries.smul_eq_C_mul,hv,hv,← hc]
  ring

theorem velocity_first (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    WeightedPrimeBlocks.First 1 (velocity p q) (C (gap p q)) := by
  rw [velocity,gap,map_sub]
  exact (WeightedPrimeBlocks.First.of_full (normalized_first_at q (by omega))).sub
    (WeightedPrimeBlocks.First.of_full (normalized_first_at p (by omega)))

theorem velocity_ne {p q : ℕ} (hpq : p < q) : velocity p q ≠ 0 := by
  intro h
  have hc := congrArg (coeff 1) h
  rw [velocity,map_sub,normalized_one,normalized_one,map_zero] at hc
  exact gap_ne hpq hc

theorem remainder_law (p q r : ℕ) (hp : 3 ≤ p) (hpq : p < q) (hr : 3 ≤ r) :
    EventualDigitLaw (remainder p q r) :=
  ((affineHarmonic_law r (by omega)).sub (affineHarmonic_law p (by omega))).sub
    (((affineHarmonic_law q (by omega)).sub (affineHarmonic_law p (by omega))).smul _)

theorem remainder_first (p q r : ℕ) (hp : 3 ≤ p) (hpq : p < q) (hr : 3 ≤ r) :
    FullPrimeBlocks.First (remainder p q r) 0 := by
  have sub {u v : ℚ⟦X⟧} (hu : FullPrimeBlocks.First u 0) (hv : FullPrimeBlocks.First v 0) :
      FullPrimeBlocks.First (u-v) 0 := by
    simpa only [map_neg,map_one,neg_one_mul,mul_zero,zero_mul,zero_add,add_zero,sub_eq_add_neg]
      using hu.add ((FullPrimeBlocks.First.rational_constant (-1)).mul hv)
  have h (s : ℕ) (hs : 0 < s) := affineHarmonic_first s hs
  rw [remainder,PowerSeries.smul_eq_C_mul]
  apply sub (sub (h r (by omega)) (h p (by omega)))
  simpa only [mul_zero,zero_mul,add_zero] using
    (FullPrimeBlocks.First.rational_constant (slope p q r)).mul
      (sub (h q (by omega)) (h p (by omega)))

/-- Extend any prescribed rational values on the harmonic coordinates
after removing the affine part at exponents three and four. -/
private theorem interpolation (f : ℕ → ℚ) :
    ∃ l : ℚ⟦X⟧ →ₗ[ℚ] ℚ, ∀ r, 3 ≤ r →
      l (affineHarmonic r) = f r-f 3-((r:ℚ)-3)*(f 4-f 3) := by
  let I := {n : ℕ // 5 ≤ n}
  let u : I → ℚ⟦X⟧ := fun n => affineHarmonic n.val
  let v : I → ℚ := fun n => f n.val-f 3-((n.val:ℚ)-3)*(f 4-f 3)
  have hu : LinearIndependent ℚ u := OrdinaryPrescribedComplete.affine_independent
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination ℚ u).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hu)
  let l := (Finsupp.linearCombination ℚ v).comp g
  refine ⟨l,?_⟩
  intro r hr
  by_cases h : 5 ≤ r
  · let i : I := ⟨r,h⟩
    have he := LinearMap.congr_fun hg (Finsupp.single i 1)
    simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
      LinearMap.id_apply] at he
    change Finsupp.linearCombination ℚ v (g (u i)) = v i
    rw [he,Finsupp.linearCombination_single,one_smul]
  · interval_cases r
    · have hz : affineHarmonic 3=0 := by norm_num [affineHarmonic]
      rw [hz,map_zero]
      norm_num
    · have hz : affineHarmonic 4=0 := by norm_num [affineHarmonic]
      rw [hz,map_zero]
      norm_num

theorem remainder_independent {ι : Type*} [Finite ι] (p q : ℕ)
    (hp : 3 ≤ p) (hpq : p < q) (r : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) :
    LinearIndependent ℚ (fun i => remainder p q (r i)) := by
  classical
  let := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let f : ℕ → ℚ := fun n => if n=r i then 1 else 0
  obtain ⟨l,hl⟩ := interpolation f
  have hfp : f p=0 := if_neg (hne i).1.symm
  have hfq : f q=0 := if_neg (hne i).2.symm
  have he (k : ι) : l (remainder p q (r k)) = if k=i then 1 else 0 := by
    have hv : f (r k)=(if k=i then 1 else 0) := by simp only [f,hinj.eq_iff]
    rw [remainder,map_sub,map_sub,map_smul,map_sub,hl _ (hr k),hl _ hp,
      hl q (by omega),hfp,hfq,hv,smul_eq_mul,slope,gap,gap]
    have hn : (q:ℚ)-p ≠ 0 := gap_ne hpq
    field_simp
    ring
  have hx := congrArg l hc
  simpa only [map_sum,map_smul,map_zero,he,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using hx

end
end BinomialPowerSums.Coincident.CompanionBlocks
