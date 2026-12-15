import BinomialPowerSums.GeneralCompanionAnchorFirst
import BinomialPowerSums.CoincidentOrdinaryTriple
import BinomialPowerSums.CoincidentMixedInvariants
import Mathlib.LinearAlgebra.Basis.VectorSpace

-- SOURCE: BinomialPowerSums/CompanionBlocksDirections.lean

/-!
# A second operation on normalized companion coordinates

The Leibniz direction obtained from twice the second full-prime block
minus the iterated first block kills the harmonic velocities. On the
normalized first-companion differences it measures a strictly increasing
function of the exponent. Thus it detects information that the first
operation alone loses.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ

open Filter OrdinaryBlocks CoincidentConvexity

/-- Only the second Leibniz direction is used as the output of this
partial operation. The first direction may vary with the input. -/
def second : PartialPrimeFlow.Operation where
  graph x b := ∃ a, Directions x a b
  zero := ⟨_, Directions.const (zero_mem _)⟩
  add := by
    rintro x a y b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,hu.add hv⟩
  mul := by
    rintro x a y b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,hu.mul hv⟩
  zero_image := by
    rintro a ⟨u,hu⟩
    exact hu.zero.2

theorem second_silent : second.Silent seedCoefficientRing := by
  intro c hc φ
  exact ⟨_,Directions.const (project_mem (seedCoefficientRing_le hc) φ)⟩

theorem second_constant (q : ℚ) : second.graph (C q) 0 :=
  ⟨_,Directions.const (FullPrimeBlocks.rational_constant_mem q)⟩

theorem second_sub {x y a b : ℚ⟦X⟧}
    (hx : second.graph x a) (hy : second.graph y b) :
    second.graph (x-y) (a-b) := by
  simpa only [map_neg,map_one,neg_one_mul,zero_mul,zero_add,sub_eq_add_neg] using
    second.add hx (second.mul (second_constant (-1)) hy)

/-- The harmonic digit law has weight at most one even in the second
block. -/
theorem second_harmonic {f : ℚ⟦X⟧} {q : ℚ} (hf : EventualDigitLaw f)
    (hf₀ : FullPrimeBlocks.First f (C q)) : second.graph f 0 := by
  refine ⟨C q,0,0,⟨hf₀,?_⟩,FullPrimeBlocks.First.rational_constant q,by simp⟩
  intro n
  filter_upwards [hf,rational_norm_le_one (coeff 2 f),eventually_gt_atTop (n+4)]
    with p h h₂ ho hp
  let : Fact p.Prime := ⟨hp⟩
  have hh := h hp (2*p+n) (by nlinarith)
  have hd : (2*p+n)/p=2 := by
    rw [Nat.mul_comm 2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega),add_zero]
  rw [hd] at hh
  have ht : padicNorm p (if p ∣ 2*p+n then coeff 2 f else 0) ≤ 1 := by
    split_ifs
    · exact h₂ hp
    · simp
  have hm : padicNorm p ((p:ℚ)*coeff (2*p+n) f) ≤ 1 := by
    simpa only [sub_add_cancel] using padicNorm.nonarchimedean.trans (max_le hh.le ht)
  simp only [w,m,map_zero,sub_zero,sq,mul_assoc]
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) hm).trans_lt (w_small hp)

/-- Zero-constant odd harmonic invariants also survive this operation. -/
theorem second_odd {f : ℚ⟦X⟧} (hf : OddDigitLaw.EventualLaw f)
    (hz : coeff 0 f=0) : second.graph f 0 := by
  refine ⟨0,0,0,⟨CrossConstants.odd_full_constant hf hz,?_⟩,
    (Both.const (zero_mem _)).toFirst,by simp⟩
  intro n
  filter_upwards [hf,eventually_gt_atTop (2*n+6)] with p h ho hp
  let : Fact p.Prime := ⟨hp⟩
  have hh := h hp (2*p+n) (by nlinarith)
  have hd : ¬p ∣ 2*(2*p+n)+1 := by
    intro hdiv
    rw [show 2*(2*p+n)+1=p*4+(2*n+1) by ring] at hdiv
    have := Nat.le_of_dvd (by omega : 0 < 2*n+1)
      ((Nat.dvd_add_right (dvd_mul_right p 4)).mp hdiv)
    omega
  simp only [if_neg hd,mul_zero,sub_zero] at hh
  simp only [w,m,map_zero,sub_zero,sq,mul_assoc]
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) hh.le).trans_lt (w_small hp)

/-- Height after correcting the iterated first derivative. -/
def response (r : ℕ) : ℚ := 2*height r-r

theorem response_strict {r s : ℕ} (hr : 3 ≤ r) (hrs : r < s) :
    response r < response s := by
  have h : StrictMono (fun i : ℕ => response (i+3)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hv := slope_lt (m:=1) (n:=n+3) (by decide) (by omega)
    have : height (1+1)-height 1=1/2 := by norm_num [height]
    change response (n+3) < response (n+3+1)
    unfold response
    rw [Nat.cast_add (n+3) 1,Nat.cast_one]
    linarith
  simpa only [Nat.sub_add_cancel hr,Nat.sub_add_cancel (by omega : 3 ≤ s)] using
    h (by omega : r-3<s-3)

private theorem second_scaling (s : ℕ) :
    second.graph (HarmonicDigits.scaling s) 0 :=
  ⟨0,0,0,scaling_const s,(Both.const (zero_mem _)).toFirst,by simp⟩

theorem second_coordinate (s : ℕ) (hs : 1 ≤ s) :
    second.graph (coordinate 1 s) (C (response (s+1)-response 3)) := by
  have hw : second.graph (W 2 s 1) (C (2*γ 2 s-δ 2 s)*(F 2*F s)) :=
    ⟨_,W_directions 2 s (by decide) hs⟩
  have hc : coordinate 1 s = Y s := by
    unfold coordinate HigherIndex.scaling Y HarmonicDigits.scaling
    have he (i : ℕ) : amplitude i 1=α i := rfl
    rw [he,he]
    norm_num
  have hx : 4*α 2*α s ≠ 0 := by rw [alpha_formula,alpha_formula]; positivity
  have hv : (4*α 2*α s)⁻¹*(2*γ 2 s-δ 2 s) = response (s+1)-response 3 := by
    rw [inv_mul_eq_iff_eq_mul₀ hx]
    simp only [γ,δ,first_alpha,beta_height,response,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat]
    ring
  have h3 : inverse 3*F 2=1 := by rw [seed_eq]; exact inverse_seed 3
  have ht : inverse (s+1)*F s=1 := by rw [seed_eq]; exact inverse_seed (s+1)
  rw [hc]
  convert second.mul (second_scaling s) hw using 1
  rw [zero_mul,zero_add,HarmonicDigits.scaling,← hv,map_mul C ((4*α 2*α s)⁻¹)]
  calc
    _ = C ((4*α 2*α s)⁻¹)*C (2*γ 2 s-δ 2 s)*
          ((inverse 3*F 2)*(inverse (s+1)*F s)) := by rw [h3,ht,mul_one,mul_one]
    _ = _ := by ring

end
end BinomialPowerSums.Coincident.CompanionBlocks


-- SOURCE: BinomialPowerSums/CompanionBlocksVelocities.lean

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


-- SOURCE: BinomialPowerSums/CompanionBlocksCorrection.lean

/-!
# Preserving the velocity of a prescribed pair

The first relative coordinate x and the pair velocity u satisfy
D x = u and D u = q-p. Hence 2(q-p)x-u² is fixed by D. The second
Leibniz operation detects this invariant while fixing the remaining
harmonic velocities and any zero-constant odd harmonic family.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


def relative (j p q : ℕ) : ℚ⟦X⟧ :=
  coordinate j (q-1)-coordinate j (p-1)

def residual (j p q r : ℕ) : ℚ⟦X⟧ :=
  relative j p r-C (slope p q r)*relative j p q

def corrected (p q : ℕ) : ℚ⟦X⟧ :=
  C (2*gap p q)*relative 1 p q-velocity p q^2

theorem relative_first (j p q : ℕ) (hj : 0 < j) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    WeightedPrimeBlocks.First (2*j-1) (relative j p q) (velocity p q) := by
  have h (r : ℕ) (hr : 3 ≤ r) :
      WeightedPrimeBlocks.First (2*j-1) (coordinate j (r-1))
        (HarmonicDigits.normalized r-HarmonicDigits.normalized 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      coordinate_first j (r-1) hj (by omega)
  simpa only [relative,velocity,sub_sub_sub_cancel_right] using (h q hq).sub (h p hp)

theorem residual_first (j p q r : ℕ) (hj : 0 < j) (hp : 3 ≤ p) (hpq : p < q)
    (hr : 3 ≤ r) :
    WeightedPrimeBlocks.First (2*j-1) (residual j p q r) (remainder p q r) := by
  rw [remainder_eq p q r hpq]
  simpa only [residual,zero_mul,zero_add] using
    (relative_first j p r hj hp hr).sub
      ((WeightedPrimeBlocks.First.rational_constant (by omega : 0 < 2*j-1)
        (slope p q r)).mul (relative_first j p q hj hp (by omega)))

theorem corrected_first (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) :
    WeightedPrimeBlocks.First 1 (corrected p q) 0 := by
  have hu := velocity_first p q hp (by omega)
  have hx : WeightedPrimeBlocks.First 1 (relative 1 p q) (velocity p q) :=
    relative_first 1 p q (by decide) hp (by omega)
  rw [corrected,pow_two]
  convert ((WeightedPrimeBlocks.First.rational_constant
    (by decide : 0 < 1) (2*gap p q)).mul hx).sub (hu.mul hu) using 1
  rw [map_mul,map_ofNat]
  ring

theorem corrected_second (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) :
    second.graph (corrected p q) (C (2*gap p q*(response q-response p))) := by
  have hu : second.graph (velocity p q) 0 := by
    have h (r : ℕ) (hr : 0 < r) :=
      second_harmonic (normalized_digitLaw r hr).eventual (normalized_first_at r hr)
    simpa only [velocity,sub_zero] using second_sub (h q (by omega)) (h p (by omega))
  have hx : second.graph (relative 1 p q) (C (response q-response p)) := by
    simpa only [relative,Nat.sub_add_cancel (by omega : 1 ≤ p),
      Nat.sub_add_cancel (by omega : 1 ≤ q),← map_sub,sub_sub_sub_cancel_right] using
      second_sub (second_coordinate (q-1) (by omega)) (second_coordinate (p-1) (by omega))
  rw [corrected,pow_two,map_mul C (2*gap p q)]
  simpa only [zero_mul,zero_add,mul_zero,sub_zero] using
    second_sub (second.mul (second_constant (2*gap p q)) hx) (second.mul hu hu)

/-- The zeroth stage retains the corrected pair invariant and all
residual velocities over the entire seed derivative field. -/
theorem initial {ι κ : Type*} [Finite ι]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field seeds) (fun o : Option (ι ⊕ κ) =>
      rationalLift (o.elim (corrected p q)
        (Sum.elim (fun i => remainder p q (r i)) v))) := by
  let z : ι ⊕ κ → ℚ⟦X⟧ := Sum.elim (fun i => remainder p q (r i)) v
  have hi : AlgebraicIndependent (field seeds) (fun i => rationalLift (z i)) := by
    have h := MixedDigits.independent_of_linearIndependent
      (fun i => remainder p q (r i)) v (fun i => remainder_law p q (r i) hp hpq (hr i))
      hv (remainder_independent p q hp hpq r hr hinj hne) hlin
    convert h using 1
    funext i
    cases i <;> rfl
  have hzs : ∀ i, second.graph (z i) 0 := by
    rintro (i|k)
    · apply second_harmonic (q:=0) (remainder_law p q (r i) hp hpq (hr i))
      rw [map_zero]
      exact remainder_first p q (r i) hp hpq (hr i)
    · exact second_odd (hv k) (hz k)
  let a := 2*gap p q*(response q-response p)
  have hne₀ : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (gap_ne hpq))
      (sub_pos.mpr (response_strict hp hpq)).ne'
  have ha : liftQ (C a) ∈ SeedInvariantScalars.coefficientRing z := by
    rw [liftQ,PowerSeries.map_C]
    exact (SeedInvariantScalars.coefficientRing z).algebraMap_mem _
  have hca : (C a : ℚ⟦X⟧) ≠ 0 := by
    intro h
    exact hne₀ (by simpa using congrArg (constantCoeff (R:=ℚ)) h)
  exact GradedPrimeFlow.constant_replace second second_silent
    (corrected p q) (C a) z (corrected_second p q hp hpq) (second_constant a)
    hzs ha hca hi

end
end BinomialPowerSums.Coincident.CompanionBlocks
