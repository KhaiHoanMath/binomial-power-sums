import BinomialPowerSums.GeneralCompanionAnchorFirst
import BinomialPowerSums.CoincidentOrdinaryTriple
import BinomialPowerSums.CoincidentMixedInvariants
import Mathlib.LinearAlgebra.Basis.VectorSpace
import BinomialPowerSums.RationalDifferentialOrder
import BinomialPowerSums.SeedAlternatingTaylorContinuation
import Mathlib.Logic.Equiv.Set
import BinomialPowerSums.SignedPrescribedUniform
import BinomialPowerSums.DiscreteChebyshevExtension
import BinomialPowerSums.SignedPrescribedSextic
import BinomialPowerSums.MixedTowerVariableIndices
import BinomialPowerSums.HalfTower
import BinomialPowerSums.CoincidentCrossConstants
import BinomialPowerSums.InfiniteCompanionGermFields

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
    have he (i : ℕ) : HigherIndex.amplitude i 1=α i := rfl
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
  · rfl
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


-- SOURCE: BinomialPowerSums/CompanionBlocksEuler.lean

/-!
# From rational differential equations to restored Euler operators

After clearing denominators the coefficient recurrence evaluates its
polynomial at the output index. In the normal form used for factorial
restoration the Euler operator acts before shifting, so each polynomial
must be translated by its shift. For the alternating sign we first
transport the coefficient recurrence through the substitution z = -x².
Both constructions respect the order bound and work simultaneously on
all Taylor inputs, including the initial rows.
-/

namespace BinomialPowerSums.SeedEulerTransfer

open Polynomial Finset DifferentialBound SeedFactorialContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation
  SeedBesselProductContinuation Companions
open scoped RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {d m : ℕ}

/-- Translate each polynomial so that the Euler action precedes the shift. -/
def translate (P : Fin (d+1) → ℚ[X]) (i : Fin (d+1)) : ℚ[X] :=
  (P i).comp (X+C (i.val:ℚ))

theorem translate_ne (P : Fin (d+1) → ℚ[X]) (h : P 0 ≠ 0) :
    translate P ≠ 0 := by
  intro he
  apply h
  simpa [translate] using congrFun he 0

theorem translate_bound (P : Fin (d+1) → ℚ[X]) (h : ∀ i,(P i).natDegree ≤ m)
    (i : Fin (d+1)) : (translate P i).natDegree ≤ m :=
  natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_add_le ..)).trans
    (by simpa using h i))

def outputs (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i,if i.val ≤ n then (P i).eval (n:ℚ)*u (n-i.val) else 0

theorem translate_apply (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    applyOperator (translate P) (constantSeries u) = constantSeries (outputs P u) := by
  funext n
  rw [constantSeries_apply,outputs,map_sum]
  unfold applyOperator
  apply Finset.sum_congr rfl
  intro i _
  rw [shift]
  by_cases hi : i.val ≤ n
  · rw [if_pos hi,if_pos hi,eulerAction,constantSeries_apply,action_constant,
      coeff_zero_eq_eval_zero,translate,eval_comp,eval_add,eval_X,eval_C,zero_add,
      eval_comp,eval_add,eval_X,eval_C,Nat.cast_sub hi,sub_add_cancel]
  · rw [if_neg hi,if_neg hi,map_zero]

theorem translate_iff (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    EulerEquation P u ↔ applyOperator (translate P) (constantSeries u) = 0 := by
  rw [translate_apply,← map_zero constantSeries,constantSeries_injective.eq_iff]
  exact ⟨fun h => funext h,fun h n => congrFun h n⟩

/-- A fixed nonzero rational differential operator on ordinary Taylor
series has one nonzero Euler operator of no greater order. -/
theorem ordinary_of_ne (R : Fin (m+1) → RatFunc ℚ) (hR : ∃ i,R i ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (constantSeries u) = 0) := by
  obtain ⟨d,P,hP,hdeg,h⟩ := eulerEquation_of_rational_operator R hR
  exact ⟨d,translate P,translate_ne P hP,translate_bound P hdeg,
    fun u => (h u).trans (translate_iff P u)⟩

/-- Coefficients of a Taylor series after substituting -x². -/
def signed (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n%2=0 then (-1:ℚ)^(n/2)*u (n/2) else 0

@[simp] theorem signed_even (u : ℕ → ℚ) (n : ℕ) :
    signed u (2*n) = (-1:ℚ)^n*u n := by
  rw [signed,if_pos (by omega),show 2*n/2=n by omega]

@[simp] theorem signed_odd (u : ℕ → ℚ) (n : ℕ) :
    signed u (2*n+1)=0 := by
  rw [signed,if_neg (by omega)]

def evenInput (u : ℕ → ℚ) : LogSeries ℚ := constantSeries (signed u)

theorem evenInput_even (u : ℕ → ℚ) (n : ℕ) :
    evenInput u (2*n) = C ((-1:ℚ)^n*u n) := by
  rw [evenInput,constantSeries_apply,signed_even]

theorem evenInput_odd (u : ℕ → ℚ) (n : ℕ) :
    evenInput u (2*n+1) = 0 := by
  rw [evenInput,constantSeries_apply,signed_odd,map_zero]

theorem evenInput_mem (u : ℕ → ℚ) : evenInput u ∈ evenXSpace :=
  evenInput_odd u

private theorem sign_sq (n : ℕ) : (-1:ℚ)^n*(-1:ℚ)^n=1 := by
  rw [← mul_pow]
  norm_num

theorem evenPullback_evenInput (u : ℕ → ℚ) : evenPullback (evenInput u)=constantSeries u := by
  funext n
  change (-1:ℚ)^n • evenInput u (2*n)=C (u n)
  rw [evenInput_even,smul_C,smul_eq_mul,← mul_assoc,sign_sq,one_mul]

theorem evenInput_eq {u : ℕ → ℚ} {f : LogSeries ℚ} (hf : f ∈ evenXSpace)
    (he : evenPullback f=constantSeries u) : evenInput u=f := by
  funext n
  rcases (show (∃ k,n=2*k) ∨ ∃ k,n=2*k+1 from by
    by_cases h : n%2=0
    · exact .inl ⟨n/2,by omega⟩
    · exact .inr ⟨n/2,by omega⟩) with ⟨k,rfl⟩|⟨k,rfl⟩
  · have hk := congrFun he k
    change (-1:ℚ)^k • f (2*k)=C (u k) at hk
    rw [evenInput_even,← smul_eq_mul ((-1:ℚ)^k) (u k),← smul_C,← hk,smul_smul,sign_sq,one_smul]
  · exact (evenInput_odd u k).trans (hf k).symm

theorem evenInput_companion (r j : ℕ) :
    evenInput (alternatingCompanion r j) = restore r (primitive r (-1:ℚ) (2*j)) :=
  evenInput_eq (even_primitive_mem_evenXSpace r j) (evenPullback_even_primitive r j)

private def twice (i : Fin (d+1)) : Fin (2*d+1) :=
  ⟨2*i.val,by have := i.isLt; omega⟩

private theorem twice_injective (d : ℕ) : Function.Injective (@twice d) := by
  intro i j h
  have he : 2*i.val=2*j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Only even shifts occur under the quadratic substitution. -/
def double (P : Fin (d+1) → ℚ[X]) (k : Fin (2*d+1)) : ℚ[X] :=
  if k.val%2=0 then C ((-1:ℚ)^(k.val/2))*
    (P ⟨k.val/2,by have := k.isLt; omega⟩).comp (C (1/2)*X) else 0

private theorem double_twice (P : Fin (d+1) → ℚ[X]) (i : Fin (d+1)) :
    double P (twice i) = C ((-1:ℚ)^i.val)*(P i).comp (C (1/2)*X) := by
  unfold double
  have he : (twice i).val%2=0 := by dsimp [twice]; omega
  have hv : (twice i).val/2=i.val := by dsimp [twice]; omega
  rw [if_pos he]
  simp only [hv,Fin.eta]

private theorem double_ne (P : Fin (d+1) → ℚ[X]) (hP : P 0 ≠ 0) :
    double P 0 ≠ 0 := by
  intro h
  change double P (twice 0)=0 at h
  rw [double_twice,Fin.val_zero,pow_zero,map_one,one_mul] at h
  have hh := congrArg (fun f : ℚ[X] => f.comp (C 2*X)) h
  have hc : (C (1/2)*X : ℚ[X]).comp (C 2*X)=X := by
    rw [mul_comp,C_comp,X_comp,← mul_assoc,← map_mul]
    norm_num
  apply hP
  simpa only [comp_assoc,hc,comp_X,zero_comp] using hh

private theorem double_bound (P : Fin (d+1) → ℚ[X]) (hP : ∀ i,(P i).natDegree ≤ m)
    (k : Fin (2*d+1)) : (double P k).natDegree ≤ m := by
  unfold double
  split
  · apply (natDegree_mul_le ..).trans
    rw [natDegree_C,zero_add]
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_mul_le ..)).trans
      (by simpa using hP ⟨k.val/2,by have := k.isLt; omega⟩))
  · simp

theorem double_outputs (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    outputs (double P) (signed u)=signed (outputs P u) := by
  funext n
  have he : outputs (double P) (signed u) n =
      ∑ i : Fin (d+1),if 2*i.val ≤ n then
        (C ((-1:ℚ)^i.val)*(P i).comp (C (1/2)*X)).eval (n:ℚ)*
          signed u (n-2*i.val) else 0 := by
    unfold outputs
    symm
    apply Fintype.sum_of_injective twice (twice_injective d)
    · intro k hk
      have ho : k.val%2 ≠ 0 := by
        intro h
        apply hk
        exact ⟨⟨k.val/2,by have := k.isLt; omega⟩, Fin.ext (by dsimp [twice]; omega)⟩
      simp [double,ho]
    · intro i
      simp only [double_twice]
      rfl
  rw [he]
  by_cases hn : n%2=0
  · obtain ⟨a,rfl⟩ : ∃ a,n=2*a := ⟨n/2,by omega⟩
    rw [signed_even,outputs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val ≤ a
    · rw [if_pos (by omega),if_pos hi,← Nat.mul_sub,signed_even,eval_mul,eval_C,
        eval_comp,eval_mul,eval_C,eval_X,Nat.cast_mul,Nat.cast_ofNat]
      have heval : (1/2:ℚ)*(2*a)=(a:ℚ) := by ring
      rw [heval]
      have hs : (-1:ℚ)^i.val*(-1:ℚ)^(a-i.val)=(-1:ℚ)^a := by
        rw [← pow_add,Nat.add_sub_of_le hi]
      calc
        _ = ((-1:ℚ)^i.val*(-1:ℚ)^(a-i.val))*((P i).eval (a:ℚ)*u (a-i.val)) := by ring
        _ = _ := by rw [hs]
    · rw [if_neg (by omega),if_neg hi,mul_zero]
  · rw [show signed (outputs P u) n=0 from if_neg hn]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rw [signed,if_neg (by omega),mul_zero]
    · rfl

theorem double_iff (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    EulerEquation P u ↔ EulerEquation (double P) (signed u) := by
  change (∀ n, outputs P u n=0) ↔ ∀ n, outputs (double P) (signed u) n=0
  rw [double_outputs]
  constructor
  · intro h n
    simp [signed,h]
  · intro h n
    have hh := h (2*n)
    rw [signed_even] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))

/-- The signed Taylor input is transported by -x². Its Euler degree
is unchanged because the Euler variable is merely divided by two. -/
theorem alternating_of_ne (R : Fin (m+1) → RatFunc ℚ) (hR : ∃ i,R i ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (evenInput u) = 0) := by
  obtain ⟨d,P,hP,hdeg,h⟩ := eulerEquation_of_rational_operator R hR
  exact ⟨2*d,translate (double P),translate_ne _ (double_ne P hP),
    translate_bound _ (double_bound P hdeg),
    fun u => (h u).trans ((double_iff P u).trans (translate_iff _ _))⟩

theorem ordinary (R : Fin (m+1) → RatFunc ℚ) (hR : R (Fin.last m) ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (constantSeries u) = 0) :=
  ordinary_of_ne R ⟨_,hR⟩

theorem alternating (R : Fin (m+1) → RatFunc ℚ) (hR : R (Fin.last m) ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (evenInput u) = 0) :=
  alternating_of_ne R ⟨_,hR⟩

end
end BinomialPowerSums.SeedEulerTransfer


-- SOURCE: BinomialPowerSums/CompanionBlocksStage.lean

/-!
# A simultaneous recovery step with two recurring ordinary rows

At the first step the retained invariant is the quadratic correction,
and the distinguished moving coordinate is the pair velocity. Later,
the velocity itself is retained and the relative row is recovered by
its nonzero derivative. The same triangular change of coordinates works
at all stages, including an empty group of newly selected exponents.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


/-- The retained parameter after k stages. -/
def retained (p q k : ℕ) : ℚ⟦X⟧ :=
  if k=0 then corrected p q else velocity p q

def moving (j p q : ℕ) : ℚ⟦X⟧ :=
  if j=1 then velocity p q else relative j p q

def speed (j p q : ℕ) : ℚ⟦X⟧ :=
  if j=1 then C (gap p q) else velocity p q

private theorem moving_first (j p q : ℕ) (hj : 0 < j) (hp : 3 ≤ p) (hpq : p < q) :
    WeightedPrimeBlocks.First (2*j-1) (moving j p q) (speed j p q) := by
  by_cases he : j=1
  · subst j
    exact velocity_first p q hp (by omega)
  · rw [moving,speed,if_neg he,if_neg he]
    exact relative_first j p q hj hp (by omega)

private theorem speed_first (j p q : ℕ) (hj : 0 < j) (hp : 3 ≤ p) (hpq : p < q) :
    WeightedPrimeBlocks.First (2*j-1) (speed j p q) 0 := by
  by_cases he : j=1
  · subst j
    exact WeightedPrimeBlocks.First.rational_constant (by decide : 0 < 1) _
  · rw [speed,if_neg he]
    exact (velocity_first p q hp (by omega)).raise (by omega)

private theorem speed_ne (j p q : ℕ) (hpq : p < q) : speed j p q ≠ 0 := by
  rw [speed]
  split
  · intro h
    exact gap_ne hpq (by simpa using congrArg (constantCoeff (R:=ℚ)) h)
  · exact velocity_ne hpq

private theorem retained_first (p q k : ℕ) (hp : 3 ≤ p) (hpq : p < q) :
    WeightedPrimeBlocks.First (2*(k+1)-1) (retained p q k) 0 := by
  by_cases he : k=0
  · subst k
    exact corrected_first p q hp hpq
  · rw [retained,if_neg he]
    exact (velocity_first p q hp (by omega)).raise (by omega)

private theorem lifted_constant (A : Subalgebra (field seeds) L) (c : ℚ) :
    rationalLift (C c) ∈ A := by
  rw [rationalLift_C]
  exact A.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem (field seeds) _⟩ : field seeds)

private theorem lifted_relative (A : Subalgebra (field seeds) L) (j p q : ℕ)
    (hp : 3 ≤ p) (hq : 3 ≤ q)
    (ha : rationalLift (U (p-1) j) ∈ A) (hb : rationalLift (U (q-1) j) ∈ A) :
    rationalLift (relative j p q) ∈ A :=
  GeneralCompanionAnchor.First.relative_coordinate_mem A j (q-1) (p-1)
    (by omega) (by omega) hb ha

/-- Recover the two reference rows and the freshly assigned group at
index k+1, preserving every other supplied invariant. -/
theorem recover_stage {ι κ : Type*} [Finite ι] [Finite κ]
    (p q k : ℕ) (hp : 3 ≤ p) (hpq : p < q)
    (r : ι → ℕ) (hr : ∀ i,3 ≤ r i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,WeightedPrimeBlocks.First (2*(k+1)-1) (v i) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (remainder p q (r i)))
        (fun o : Option κ => rationalLift (o.elim (retained p q k) v)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o : Option (Option ι) => rationalLift
        (o.elim (U (p-1) (k+1)) (fun a =>
          a.elim (U (q-1) (k+1)) (fun i => U (r i-1) (k+1)))))
        (fun o : Option κ => rationalLift (o.elim (velocity p q) v))) := by
  let j := k+1
  have hj : 0 < j := Nat.succ_pos _
  let w : Option κ → ℚ⟦X⟧ := fun o => o.elim (retained p q k) v
  have hw (o : Option κ) : WeightedPrimeBlocks.First (2*j-1) (w o) 0 := by
    cases o
    · exact retained_first p q k hp hpq
    · exact hv _
  have hmem : liftQ (speed j p q) ∈ SeedInvariantScalars.coefficientRing w := by
    by_cases he : j=1
    · rw [speed,if_pos he,liftQ,PowerSeries.map_C]
      exact (SeedInvariantScalars.coefficientRing w).algebraMap_mem _
    · have he' : speed j p q=w none := by
        change speed j p q=retained p q k
        rw [speed,retained,if_neg he,if_neg (by omega : k≠0)]
      rw [he']
      exact SeedInvariantScalars.invariant_mem w none
  have hh (i : ι) : WeightedPrimeBlocks.First (2*j-1) (remainder p q (r i)) 0 := by
    have h := WeightedPrimeBlocks.First.of_full (remainder_first p q (r i) hp hpq (hr i))
    by_cases he : j=1
    · rw [he]
      exact h
    · exact h.raise (by omega)
  have hx := moving_first j p q hj hp hpq
  have hy := fun i => residual_first j p q (r i) hj hp hpq (hr i)
  have hodd := GradedPrimeFlow.affine_replace
    (operation (2*j-1) (by omega)) (operation_silent _ (by omega))
    (moving j p q) (speed j p q) (fun i => residual j p q (r i))
    (fun i => remainder p q (r i)) w hx (speed_first j p q hj hp hpq)
    hy hh hw hmem (speed_ne j p q hpq) hi
  let z : Option ι ⊕ Option κ → ℚ⟦X⟧ := Sum.elim (fun o =>
    o.elim (moving j p q) (fun i => residual j p q (r i))) w
  have hz : AlgebraicIndependent (field seeds) (fun i => rationalLift (z i)) := by
    convert hodd using 1
    funext i
    cases i <;> rfl
  have hz₀ (i) : WeightedPrimeBlocks.First (2*j) (z i) 0 := by
    rcases i with (_|i) | o
    · exact hx.raise (by omega)
    · exact (hy i).raise (by omega)
    · exact (hw o).raise (by omega)
  have heven := GradedPrimeFlow.constant_replace
    (operation (2*j) (by omega)) (operation_silent _ (by omega))
    (U (p-1) j) (C (HigherIndex.amplitude (p-1) j)*F (p-1)) z
    (row_first (p-1) j hj) (row_velocity_invariant (p-1) j (2*j) (by omega)) hz₀
    (SeedInvariantScalars.seedRing_mem z (row_velocity_mem (p-1) j (by omega)))
    (row_velocity_ne_zero (p-1) j) hz
  let e : Option (Option ι) ⊕ Option κ → Option (Option ι ⊕ Option κ) :=
    Sum.elim (fun o => o.elim none (fun i => some (Sum.inl i)))
      (fun o => some (Sum.inr o))
  have he : Function.Injective e := by
    rintro ((_ | i) | a) ((_ | l) | b) h <;> simp [e] at h ⊢ <;> assumption
  apply independent_of_mem_adjoin (heven.comp e he)
  let original : Option (Option ι) ⊕ Option κ → L :=
    Sum.elim (fun o => rationalLift (o.elim (U (p-1) j)
      (fun a => a.elim (U (q-1) j) (fun i => U (r i-1) j))))
      (fun o => rationalLift (o.elim (velocity p q) v))
  let A := Algebra.adjoin (field seeds) (Set.range original)
  have hm (i) : original i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  have hu : rationalLift (velocity p q) ∈ A := hm (Sum.inr none)
  have hP : rationalLift (U (p-1) j) ∈ A := hm (Sum.inl none)
  have hQ := lifted_relative A j p q hp (by omega) hP (hm (Sum.inl (some none)))
  rintro ((_ | (_ | i)) | (_ | l))
  · exact hP
  · change rationalLift (moving j p q) ∈ A
    rw [moving]
    split
    · exact hu
    · exact hQ
  · change rationalLift (residual j p q (r i)) ∈ A
    rw [residual,map_sub,map_mul]
    exact A.sub_mem
      (lifted_relative A j p (r i) hp (hr i) hP (hm (Sum.inl (some (some i)))))
      (A.mul_mem (lifted_constant A _) hQ)
  · change rationalLift (retained p q k) ∈ A
    by_cases he : k=0
    · subst k
      change rationalLift (corrected p q) ∈ A
      rw [corrected,map_sub,map_mul,map_pow]
      exact A.sub_mem (A.mul_mem (lifted_constant A _) hQ) (A.pow_mem hu 2)
    · rw [retained,if_neg he]
      exact hu
  · exact hm (Sum.inr (some l))

end
end BinomialPowerSums.Coincident.CompanionBlocks


-- SOURCE: BinomialPowerSums/CompanionBlocksTower.lean

/-!
# All stages of the two-reference tower

At each step the indices prescribed for this step are separated from
the other indices. Earlier rows and all unused velocities are fixed by
the new odd-weight operation. The two reference rows grow at each step,
whether or not any of the other exponents was assigned to this step.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


def pair (p q : ℕ) (n : ℕ) (b : Bool) : ℚ⟦X⟧ :=
  if b then U (p-1) (n+1) else U (q-1) (n+1)

def stage {ι : Type*} (p q : ℕ) (r j : ι → ℕ) (k : ℕ) (i : ι) : ℚ⟦X⟧ :=
  if j i ≤ k then U (r i-1) (j i) else remainder p q (r i)

abbrev Index (ι κ : Type*) (k : ℕ) := Option ((ι ⊕ κ) ⊕ (Fin k × Bool))

def family {ι κ : Type*} (p q : ℕ) (r j : ι → ℕ) (v : κ → ℚ⟦X⟧) (k : ℕ) :
    Index ι κ k → ℚ⟦X⟧ :=
  fun o => o.elim (retained p q k)
    (Sum.elim (Sum.elim (stage p q r j k) v) (fun z => pair p q z.1.val z.2))

def splitIndex {ι : Type*} (s : Set ι) (κ : Type*) (k : ℕ) [DecidablePred (· ∈ s)] :
    Index (s ⊕ (sᶜ : Set ι)) κ k ≃ Index ι κ k :=
  Equiv.optionCongr (Equiv.sumCongr
    (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl κ)) (Equiv.refl _))

def selectStage {ι : Type*} (s : Set ι) (κ : Type*) (k : ℕ) :
    s ⊕ Index (sᶜ : Set ι) κ k → Index ι κ k :=
  Sum.elim (fun i => some (Sum.inl (Sum.inl i.val)))
    (Option.map (Sum.map (Sum.map Subtype.val id) id))

theorem selectStage_injective {ι : Type*} (s : Set ι) (κ : Type*) (k : ℕ) :
    Function.Injective (selectStage s κ k) := by
  classical
  let t : Set ι := sᶜ
  let f : Index (s ⊕ t) κ k → s ⊕ Index t κ k
    | none => .inr none
    | some (.inl (.inl (.inl i))) => .inl i
    | some (.inl (.inl (.inr i))) => .inr (some (.inl (.inl i)))
    | some (.inl (.inr a)) => .inr (some (.inl (.inr a)))
    | some (.inr z) => .inr (some (.inr z))
  let g : s ⊕ Index t κ k → Index (s ⊕ t) κ k :=
    Sum.elim (fun i => some (Sum.inl (Sum.inl (Sum.inl i))))
      (Option.map (Sum.map (Sum.map Sum.inr id) id))
  have hf : Function.LeftInverse f g := by
    rintro (i | (_ | ((a|b)|z))) <;> rfl
  have he : selectStage s κ k=(splitIndex s κ k) ∘ g := by
    funext x
    rcases x with i | (_ | ((a|b)|z)) <;> rfl
  rw [he]
  exact (splitIndex s κ k).injective.comp hf.injective

def insertPair (σ τ κ : Type*) (k : ℕ) :
    Index (σ ⊕ τ) κ (k+1) → Option (Option σ) ⊕ Index τ κ k
  | none => Sum.inr none
  | some (.inl (.inl (.inl i))) => Sum.inl (some (some i))
  | some (.inl (.inl (.inr i))) => Sum.inr (some (Sum.inl (Sum.inl i)))
  | some (.inl (.inr b)) => Sum.inr (some (Sum.inl (Sum.inr b)))
  | some (.inr (n,b)) => (finSuccEquivLast n).elim
      (if b then Sum.inl none else Sum.inl (some none))
      (fun m => Sum.inr (some (Sum.inr (m,b))))

theorem insertPair_injective (σ τ κ : Type*) (k : ℕ) :
    Function.Injective (insertPair σ τ κ k) := by
  let f : Option (Option σ) ⊕ Index τ κ k → Index (σ ⊕ τ) κ (k+1)
    | .inl none => some (Sum.inr (Fin.last k,true))
    | .inl (some none) => some (Sum.inr (Fin.last k,false))
    | .inl (some (some i)) => some (Sum.inl (Sum.inl (Sum.inl i)))
    | .inr none => none
    | .inr (some (.inl (.inl i))) => some (Sum.inl (Sum.inl (Sum.inr i)))
    | .inr (some (.inl (.inr b))) => some (Sum.inl (Sum.inr b))
    | .inr (some (.inr (n,b))) => some (Sum.inr (n.castSucc,b))
  suffices Function.LeftInverse f (insertPair σ τ κ k) from this.injective
  rintro (_ | (((i|i)|u)|⟨n,b⟩))
  · rfl
  · rfl
  · rfl
  · rfl
  · refine Fin.lastCases ?_ (fun m => ?_) n
    · cases b <;> simp [insertPair,f]
    · simp [insertPair,f]

/-- The invariant and the two growing reference families are retained
through every finite stage. -/
theorem stages {ι κ : Type*} [Finite ι] [Finite κ]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) (k : ℕ) :
    AlgebraicIndependent (field seeds) (fun z => rationalLift (family p q r j v k z)) := by
  classical
  induction k with
  | zero =>
    let e : Index ι κ 0 ≃ Option (ι ⊕ κ) :=
      Equiv.optionCongr (Equiv.sumEmpty (ι ⊕ κ) (Fin 0 × Bool))
    convert (initial p q hp hpq r hr hinj hne v hv hz hlin).comp e e.injective using 1
    funext z
    rcases z with _ | ((i|b)|⟨n,u⟩)
    · rfl
    · change rationalLift (stage p q r j 0 i) = rationalLift (remainder p q (r i))
      rw [stage,if_neg (by have := hj i; omega)]
    · rfl
    · exact Fin.elim0 n
  | succ k ih =>
    let s : Set ι := {i | j i=k+1}
    let t : Set ι := sᶜ
    let rest : (t ⊕ κ) ⊕ (Fin k × Bool) → ℚ⟦X⟧ :=
      Sum.elim (Sum.elim (fun i => stage p q r j k i.val) v)
        (fun z => pair p q z.1.val z.2)
    have hold : AlgebraicIndependent (field seeds)
        (Sum.elim (fun i : s => rationalLift (remainder p q (r i.val)))
          (fun o : Index t κ k => rationalLift (o.elim (retained p q k) rest))) := by
      convert ih.comp (selectStage s κ k) (selectStage_injective s κ k) using 1
      funext z
      rcases z with i | (_ | ((i|b)|a))
      · change rationalLift (remainder p q (r i.val)) = rationalLift (stage p q r j k i.val)
        have he : j i.val=k+1 := i.property
        rw [stage,if_neg (by omega)]
      · rfl
      · rfl
      · rfl
      · rfl
    have hrest : ∀ i, WeightedPrimeBlocks.First (2*(k+1)-1) (rest i) 0 := by
      rintro ((i|b)|⟨n,u⟩)
      · change WeightedPrimeBlocks.First _ (stage p q r j k i.val) 0
        rw [stage]
        split
        · exact row_invariant (hj i.val) (by omega)
        · have h := WeightedPrimeBlocks.First.of_full
            (remainder_first p q (r i.val) hp hpq (hr i.val))
          by_cases he : k=0
          · rw [he]
            exact h
          · exact h.raise (by omega)
      · exact CrossConstants.odd_weighted_full_constant (hv b) (hz b) _ (by omega)
      · change WeightedPrimeBlocks.First _ (pair p q n.val u) 0
        rw [pair]
        split <;> exact row_invariant (by omega) (by have := n.isLt; omega)
    have hnew := recover_stage p q k hp hpq (fun i : s => r i.val)
      (fun i => hr i.val) rest hrest hold
    apply (algebraicIndependent_equiv (splitIndex s κ (k+1))).mp
    convert hnew.comp (insertPair s t κ k) (insertPair_injective s t κ k) using 1
    funext z
    rcases z with _ | (((i|i)|b)|⟨n,u⟩)
    · rfl
    · change rationalLift (stage p q r j (k+1) i.val) = rationalLift (U (r i.val-1) (k+1))
      have he : j i.val=k+1 := i.property
      simp only [stage,he,le_refl,if_true]
    · change rationalLift (stage p q r j (k+1) i.val) = rationalLift (stage p q r j k i.val)
      have he : j i.val ≠ k+1 := i.property
      have hh : (j i.val ≤ k+1) ↔ (j i.val ≤ k) := by omega
      simp only [stage,hh]
    · rfl
    · refine Fin.lastCases ?_ (fun m => ?_) n
      · cases u <;> simp [insertPair,splitIndex,family,pair]
      · simp [insertPair,splitIndex,family,rest]

end
end BinomialPowerSums.Coincident.CompanionBlocks


-- SOURCE: BinomialPowerSums/CompanionBlocksRotating.lean

/-!
# Changing the two ordinary reference exponents

When no additional row is scheduled at the current stage the two
exponents can be chosen freely. In a stage with additional rows,
any pair whose velocities are still available can serve as references.
These include exponents scheduled for later stages.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open PartialPrimeFlow SeedInvariantScalars
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ

/-- For a lone moving coordinate, adjoin its nonzero velocity to the
coefficient ring temporarily. It need not belong to the original ring. -/
theorem affine {ι κ : Type*} (D : Operation) (hD : D.Silent seedCoefficientRing)
    (x a : ℚ⟦X⟧) (y b : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧)
    (hx : D.graph x a) (ha : D.graph a 0)
    (hy : ∀ i,D.graph (y i) (b i)) (hb : ∀ i,D.graph (b i) 0)
    (hv : ∀ i,D.graph (v i) 0)
    (hc : Nonempty ι → liftQ a ∈ coefficientRing v) (ha₀ : a ≠ 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (b i)) (fun i => rationalLift (v i)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : Option ι => rationalLift (i.elim x y))
        (fun i => rationalLift (v i))) := by
  cases isEmpty_or_nonempty ι with
  | inr h =>
    exact GradedPrimeFlow.affine_replace D hD x a y b v hx ha hy hb hv (hc h) ha₀ hi
  | inl h =>
    let w : Option κ → ℚ⟦X⟧ := fun i => i.elim a v
    have hw (i : Option κ) : D.graph (w i) 0 := by
      cases i
      · exact ha
      · exact hv _
    have hbi : AlgebraicIndependent (coefficientRing w) (fun i => liftQ (b i)) :=
      algebraicIndependent_empty_type_iff.mpr Subtype.val_injective
    have hp := D.affine_independent (coefficientRing w) (silent w D hD hw)
      x a y b hx ha hy hb (invariant_mem w none) ha₀ hbi
    have hl := hp.map' (f:=IsScalarTower.toAlgHom (coefficientRing w) ℂ⟦X⟧ L)
      (IsFractionRing.injective ℂ⟦X⟧ L)
    have he := independent_over_field w hl
    apply (hi.comp Sum.inr Sum.inr_injective).sumElim_of_tower (S:=extendedField w) _ he
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,invariant_field_mem w (some i)⟩,rfl⟩

/-- An exponent whose velocity relative to p is available. -/
def Available {κ : Type*} (p q : ℕ) (v : κ → ℚ⟦X⟧) (a : ℕ) : Prop :=
  a=p ∨ a=q ∨ ∃ i,v i=remainder p q a

private theorem velocity_mem {κ : Type*} {p q a : ℕ} (hpq : p < q)
    (v : κ → ℚ⟦X⟧) (h : Available p q v a) :
    liftQ (velocity p a) ∈ coefficientRing (fun i : Option κ => i.elim (velocity p q) v) := by
  let w := fun i : Option κ => i.elim (velocity p q) v
  have hu : liftQ (velocity p q) ∈ coefficientRing w := invariant_mem w none
  rcases h with rfl | rfl | ⟨i,hi⟩
  · simp [velocity]
  · exact hu
  · have he := invariant_mem w (some i)
    change liftQ (v i) ∈ coefficientRing w at he
    rw [hi,remainder_eq _ _ _ hpq,map_sub,map_mul] at he
    have hc : liftQ (C (slope p q a)) ∈ coefficientRing w := by
      rw [liftQ,PowerSeries.map_C]
      exact (coefficientRing w).algebraMap_mem _
    simpa only [sub_add_cancel] using
      (coefficientRing w).add_mem he ((coefficientRing w).mul_mem hc hu)

private theorem scalar_mem (A : Subalgebra (field seeds) L) (c : ℚ) :
    rationalLift (C c) ∈ A := by
  rw [rationalLift_C]
  exact A.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem (field seeds) _⟩ : field seeds)

private theorem velocity_adjoin {κ : Type*} {p q a : ℕ} (hpq : p < q)
    (v : κ → ℚ⟦X⟧) (h : Available p q v a) (A : Subalgebra (field seeds) L)
    (hu : rationalLift (velocity p q) ∈ A) (hv : ∀ i,rationalLift (v i) ∈ A) :
    rationalLift (velocity p a) ∈ A := by
  rcases h with rfl | rfl | ⟨i,hi⟩
  · simp [velocity]
  · exact hu
  · have he := hv i
    rw [hi,remainder_eq _ _ _ hpq,map_sub,map_mul] at he
    simpa only [sub_add_cancel] using A.add_mem he (A.mul_mem (scalar_mem A (slope p q a)) hu)

private theorem velocity_diff (p a b : ℕ) :
    velocity a b=velocity p b-velocity p a := by
  simp only [velocity,sub_sub_sub_cancel_right]

/-- An ordinary stage with two freely varying references, provided the
necessary velocities have been retained whenever more rows are present. -/
theorem recover {ι κ : Type*} [Finite ι] [Finite κ]
    (p q a b j : ℕ) (hp : 3 ≤ p) (hpq : p < q)
    (ha : 3 ≤ a) (hab : a < b) (hj : 2 ≤ j)
    (r : ι → ℕ) (hr : ∀ i,3 ≤ r i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,WeightedPrimeBlocks.First (2*j-1) (v i) 0)
    (hav : Nonempty ι → Available p q v a ∧ Available p q v b)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (remainder p q (r i)))
        (fun o : Option κ => rationalLift (o.elim (velocity p q) v)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o : Option (Option ι) => rationalLift
        (o.elim (U (a-1) j) (fun l =>
          l.elim (U (b-1) j) (fun i => U (r i-1) j))))
        (fun o : Option κ => rationalLift (o.elim (velocity p q) v))) := by
  let w : Option κ → ℚ⟦X⟧ := fun o => o.elim (velocity p q) v
  have hw (o : Option κ) : WeightedPrimeBlocks.First (2*j-1) (w o) 0 := by
    cases o
    · exact (velocity_first p q hp (by omega)).raise (by omega)
    · exact hv _
  have hmem (h : Nonempty ι) : liftQ (velocity a b) ∈ coefficientRing w := by
    rw [velocity_diff p a b,map_sub]
    exact (coefficientRing w).sub_mem (velocity_mem hpq v (hav h).2) (velocity_mem hpq v (hav h).1)
  have hvel : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (velocity a (r i)))
        (fun o => rationalLift (w o))) := by
    apply independent_of_mem_adjoin hi
    let z := Sum.elim (fun i => rationalLift (velocity a (r i))) (fun o => rationalLift (w o))
    let A := Algebra.adjoin (field seeds) (Set.range z)
    have hm (i) : z i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    have hu : rationalLift (velocity p q) ∈ A := hm (Sum.inr none)
    rintro (i|o)
    · change rationalLift (remainder p q (r i)) ∈ A
      have hpa := velocity_adjoin hpq v (hav ⟨i⟩).1 A hu (fun u => hm (Sum.inr (some u)))
      have he : velocity p (r i)=velocity a (r i)+velocity p a := by
        rw [velocity_diff p a (r i),sub_add_cancel]
      rw [remainder_eq _ _ _ hpq,he,map_sub,map_add,map_mul]
      exact A.sub_mem (A.add_mem (hm (Sum.inl i)) hpa) (A.mul_mem (scalar_mem A _) hu)
    · exact hm (Sum.inr o)
  have hx := relative_first j a b (by omega) ha (by omega)
  have hy (i : ι) := relative_first j a (r i) (by omega) ha (hr i)
  have hodd := affine
    (operation (2*j-1) (by omega)) (operation_silent _ (by omega))
    (relative j a b) (velocity a b) (fun i => relative j a (r i))
    (fun i => velocity a (r i)) w hx
    ((velocity_first a b ha (by omega)).raise (by omega)) hy
    (fun i => (velocity_first a (r i) ha (hr i)).raise (by omega)) hw hmem
    (velocity_ne hab) hvel
  let z : Option ι ⊕ Option κ → ℚ⟦X⟧ :=
    Sum.elim (fun o => o.elim (relative j a b) (fun i => relative j a (r i))) w
  have hz : AlgebraicIndependent (field seeds) (fun i => rationalLift (z i)) := by
    convert hodd using 1
    funext i
    cases i <;> rfl
  have hz₀ (i) : WeightedPrimeBlocks.First (2*j) (z i) 0 := by
    rcases i with (_|i) | o
    · exact hx.raise (by omega)
    · exact (hy i).raise (by omega)
    · exact (hw o).raise (by omega)
  have heven := GradedPrimeFlow.constant_replace
    (operation (2*j) (by omega)) (operation_silent _ (by omega))
    (U (a-1) j) (C (HigherIndex.amplitude (a-1) j)*F (a-1)) z
    (row_first (a-1) j (by omega)) (row_velocity_invariant (a-1) j (2*j) (by omega)) hz₀
    (seedRing_mem z (row_velocity_mem (a-1) j (by omega)))
    (row_velocity_ne_zero (a-1) j) hz
  let E : Option (Option ι) ⊕ Option κ → Option (Option ι ⊕ Option κ) :=
    Sum.elim (fun o => o.elim none (fun i => some (Sum.inl i)))
      (fun o => some (Sum.inr o))
  have hE : Function.Injective E := by
    rintro ((_ | i) | c) ((_ | l) | d) h <;> simp [E] at h ⊢ <;> assumption
  apply independent_of_mem_adjoin (heven.comp E hE)
  let original : Option (Option ι) ⊕ Option κ → L :=
    Sum.elim (fun o => rationalLift (o.elim (U (a-1) j)
      (fun l => l.elim (U (b-1) j) (fun i => U (r i-1) j))))
      (fun o => rationalLift (w o))
  let A := Algebra.adjoin (field seeds) (Set.range original)
  have hm (i) : original i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  have hA : rationalLift (U (a-1) j) ∈ A := hm (Sum.inl none)
  rintro ((_ | (_ | i)) | o)
  · exact hA
  · exact GeneralCompanionAnchor.First.relative_coordinate_mem A j (b-1) (a-1)
      (by omega) (by omega) (hm (Sum.inl (some none))) hA
  · exact GeneralCompanionAnchor.First.relative_coordinate_mem A j (r i-1) (a-1)
      (by have := hr i; omega) (by omega) (hm (Sum.inl (some (some i)))) hA
  · exact hm (Sum.inr o)

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating


-- SOURCE: BinomialPowerSums/CompanionBlocksRotatingTower.lean

/-!
# Changing the ordinary pair at every index

At a stage with no additional rows we can use any two distinct
exponents. At a stage with additional rows we can draw on the initial
pair and all exponents whose individual rows are scheduled later.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ

def pair (P Q : ℕ → ℕ) (n : ℕ) (b : Bool) : ℚ⟦X⟧ :=
  CompanionBlocks.pair (P n) (Q n) n b

def family {ι κ : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) (v : κ → ℚ⟦X⟧) (k : ℕ) :
    Index ι κ k → ℚ⟦X⟧ :=
  fun o => o.elim (retained (P 0) (Q 0) k)
    (Sum.elim (Sum.elim (stage (P 0) (Q 0) r j k) v) (fun z => pair P Q z.1.val z.2))

def Source {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) (n a : ℕ) : Prop :=
  a=P 0 ∨ a=Q 0 ∨ ∃ i,r i=a ∧ n+1 < j i

def Ready {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) (k : ℕ) : Prop :=
  ∀ n,n < k → (∃ i,j i=n+1) →
    Source P Q r j n (P n) ∧ Source P Q r j n (Q n)

/-- The two references can change at every level. -/
theorem stages {ι κ : Type*} [Finite ι] [Finite κ]
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,0 < j i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) (k : ℕ)
    (hready : Ready P Q r j k) :
    AlgebraicIndependent (field seeds) (fun z => rationalLift (family P Q r j v k z)) := by
  classical
  let p := P 0
  let q := Q 0
  have hp : 3 ≤ p := hP _
  have hpq : p < q := hPQ _
  induction k with
  | zero =>
    let e : Index ι κ 0 ≃ Option (ι ⊕ κ) :=
      Equiv.optionCongr (Equiv.sumEmpty (ι ⊕ κ) (Fin 0 × Bool))
    convert (initial p q hp hpq r hr hinj hne v hv hz hlin).comp e e.injective using 1
    funext z
    rcases z with _ | ((i|b)|⟨n,u⟩)
    · rfl
    · change rationalLift (stage p q r j 0 i) = rationalLift (remainder p q (r i))
      rw [stage,if_neg (by have := hj i; omega)]
    · rfl
    · exact Fin.elim0 n
  | succ k ih =>
    have hprev := ih (fun n hn => hready n (by omega))
    let s : Set ι := {i | j i=k+1}
    let t : Set ι := sᶜ
    let rest : (t ⊕ κ) ⊕ (Fin k × Bool) → ℚ⟦X⟧ :=
      Sum.elim (Sum.elim (fun i => stage p q r j k i.val) v)
        (fun z => pair P Q z.1.val z.2)
    have hold : AlgebraicIndependent (field seeds)
        (Sum.elim (fun i : s => rationalLift (remainder p q (r i.val)))
          (fun o : Index t κ k => rationalLift (o.elim (retained p q k) rest))) := by
      convert hprev.comp (selectStage s κ k) (selectStage_injective s κ k) using 1
      funext z
      rcases z with i | (_ | ((i|b)|a))
      · change rationalLift (remainder p q (r i.val)) = rationalLift (stage p q r j k i.val)
        have he : j i.val=k+1 := i.property
        rw [stage,if_neg (by omega)]
      · rfl
      · rfl
      · rfl
      · rfl
    have hrest : ∀ i, WeightedPrimeBlocks.First (2*(k+1)-1) (rest i) 0 := by
      rintro ((i|b)|⟨n,u⟩)
      · change WeightedPrimeBlocks.First _ (stage p q r j k i.val) 0
        rw [stage]
        split
        · exact row_invariant (hj i.val) (by omega)
        · have h := WeightedPrimeBlocks.First.of_full
            (remainder_first p q (r i.val) hp hpq (hr i.val))
          by_cases he : k=0
          · rw [he]
            exact h
          · exact h.raise (by omega)
      · exact CrossConstants.odd_weighted_full_constant (hv b) (hz b) _ (by omega)
      · change WeightedPrimeBlocks.First _ (pair P Q n.val u) 0
        rw [pair,CompanionBlocks.pair]
        split <;> exact row_invariant (by omega) (by have := n.isLt; omega)
    have hnew : AlgebraicIndependent (field seeds)
        (Sum.elim (fun o : Option (Option s) => rationalLift
          (o.elim (U (P k-1) (k+1)) (fun l =>
            l.elim (U (Q k-1) (k+1)) (fun i => U (r i.val-1) (k+1)))))
          (fun o : Index t κ k => rationalLift (o.elim (velocity p q) rest))) := by
      by_cases hk : k=0
      · subst k
        exact recover_stage p q 0 hp hpq (fun i : s => r i.val)
          (fun i => hr i.val) rest hrest hold
      have hav (a : ℕ) (h : Source P Q r j k a) : Available p q rest a := by
        rcases h with h|h|⟨i,rfl,hi⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have ht : i ∈ t := by
            change ¬ j i=k+1
            omega
          refine Or.inr (Or.inr ⟨Sum.inl (Sum.inl ⟨i,ht⟩),?_⟩)
          change stage p q r j k i=remainder p q (r i)
          rw [stage,if_neg (by omega)]
      rw [retained,if_neg hk] at hold
      refine recover p q (P k) (Q k) (k+1) hp hpq (hP k) (hPQ k) (by omega)
        (fun i : s => r i.val) (fun i => hr i.val) rest hrest ?_ hold
      rintro ⟨i⟩
      obtain ⟨h₁,h₂⟩ := hready k (by omega) ⟨i.val,i.property⟩
      exact ⟨hav _ h₁,hav _ h₂⟩
    apply (algebraicIndependent_equiv (splitIndex s κ (k+1))).mp
    convert hnew.comp (insertPair s t κ k) (insertPair_injective s t κ k) using 1
    funext z
    rcases z with _ | (((i|i)|b)|⟨n,u⟩)
    · rfl
    · change rationalLift (stage p q r j (k+1) i.val) = rationalLift (U (r i.val-1) (k+1))
      have he : j i.val=k+1 := i.property
      simp only [stage,he,le_refl,if_true]
    · change rationalLift (stage p q r j (k+1) i.val) = rationalLift (stage p q r j k i.val)
      have he : j i.val ≠ k+1 := i.property
      have hh : (j i.val ≤ k+1) ↔ (j i.val ≤ k) := by omega
      simp only [stage,hh]
    · rfl
    · refine Fin.lastCases ?_ (fun m => ?_) n
      · cases u <;> simp [insertPair,splitIndex,family,pair,CompanionBlocks.pair]
      · simp [insertPair,splitIndex,family,rest]

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating


-- SOURCE: BinomialPowerSums/CompanionBlocksRotatingCompatible.lean

/-!
# Finite prefixes without a supply of future exponents

Introduce auxiliary velocities for the finitely many pair entries
outside the given family. They are used only as invariants. A pair at
a level with no new rows has no restriction at all. A pair at a level
with new rows need only avoid the individual exponents already used
or scheduled for that level.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Level n means companion index n+1. Only levels at which some
individual row is scheduled impose an avoidance condition. -/
def Compatible {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) : Prop :=
  ∀ n,(∃ i,j i=n+1) → ∀ i,j i ≤ n+1 → r i ≠ P n ∧ r i ≠ Q n

theorem compatible_stages {ι κ : Type*} [Finite ι] [Finite κ]
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,0 < j i)
    (hc : Compatible P Q r j)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) (k : ℕ) :
    AlgebraicIndependent (field seeds) (fun z => rationalLift (family P Q r j v k z)) := by
  classical
  let S := (Finset.range k).image P ∪ (Finset.range k).image Q
  let T := S.filter fun x => 3 ≤ x ∧ x ≠ P 0 ∧ x ≠ Q 0 ∧ x ∉ Set.range r
  have hT (x : T) : 3 ≤ x.val ∧ x.val ≠ P 0 ∧ x.val ≠ Q 0 ∧ x.val ∉ Set.range r :=
    (Finset.mem_filter.mp x.property).2
  let R : ι ⊕ T → ℕ := Sum.elim r Subtype.val
  let J : ι ⊕ T → ℕ := Sum.elim j (fun _ => k+1)
  have hR (i) : 3 ≤ R i := by
    rcases i with i | x
    · exact hr i
    · exact (hT x).1
  have hinjR : Function.Injective R := by
    rintro (i|x) (l|y) h
    · exact congrArg Sum.inl (hinj h)
    · exact ((hT y).2.2.2 ⟨i,h⟩).elim
    · exact ((hT x).2.2.2 ⟨l,h.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hneR (i) : R i ≠ P 0 ∧ R i ≠ Q 0 := by
    rcases i with i | x
    · exact hne i
    · exact ⟨(hT x).2.1,(hT x).2.2.1⟩
  have hJ (i) : 0 < J i := by
    rcases i with i | x
    · exact hj i
    · exact Nat.succ_pos _
  have hready : Ready P Q R J k := by
    intro n hn h
    have hrow : ∃ i,j i=n+1 := by
      rcases h with ⟨i|x,hi⟩
      · exact ⟨i,hi⟩
      · change k+1=n+1 at hi
        omega
    have hs (a : ℕ) (ha : 3 ≤ a) (ham : a ∈ S)
        (hax : ∀ i,j i ≤ n+1 → r i ≠ a) : Source P Q R J n a := by
      by_cases h₁ : a=P 0
      · exact .inl h₁
      by_cases h₂ : a=Q 0
      · exact .inr (.inl h₂)
      refine Or.inr (Or.inr ?_)
      by_cases h₃ : a ∈ Set.range r
      · obtain ⟨i,hi⟩ := h₃
        exact ⟨Sum.inl i,hi,lt_of_not_ge (fun h => hax i h hi)⟩
      · have hm : a ∈ T := Finset.mem_filter.mpr ⟨ham,ha,h₁,h₂,h₃⟩
        exact ⟨Sum.inr ⟨a,hm⟩,rfl,Nat.succ_lt_succ hn⟩
    have hm := Finset.mem_range.mpr hn
    exact ⟨hs _ (hP n) (Finset.mem_union_left _ (Finset.mem_image_of_mem P hm))
        (fun i hi => (hc n hrow i hi).1),
      hs _ ((hP n).trans (hPQ n).le) (Finset.mem_union_right _ (Finset.mem_image_of_mem Q hm))
        (fun i hi => (hc n hrow i hi).2)⟩
  have h := stages P Q hP hPQ R J hR hinjR hneR hJ v hv hz hlin k hready
  let f : Index ι κ k → Index (ι ⊕ T) κ k :=
    Option.map (Sum.map (Sum.map Sum.inl id) id)
  have hf : Function.Injective f := by
    exact Option.map_injective (Sum.map_injective.mpr
      ⟨Sum.map_injective.mpr ⟨Sum.inl_injective,Function.injective_id⟩,Function.injective_id⟩)
  convert h.comp f hf using 1
  funext z
  rcases z with _ | ((i|u)|x) <;> rfl

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating


-- SOURCE: BinomialPowerSums/CompanionBlocksRotatingInfinite.lean

/-!
# Infinite ordinary families with varying reference pairs

At each positive index take two distinct ordinary exponents. Also
assign an arbitrary family of additional distinct exponents (outside
the initial pair) one index each. Whenever individual rows occur,
the two references at that index must avoid those individual
exponents whose assigned indices are at or below that level. If
there are no such rows at a level its pair can be chosen freely.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


def rational {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) :
    (ℕ × Bool) ⊕ ι → ℚ⟦X⟧ :=
  Sum.elim (fun z => pair P Q z.1 z.2) (fun i => U (r i-1) (j i))

theorem over_odd {ι κ : Type*} [Finite κ]
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,0 < j i)
    (hc : Compatible P Q r j)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i => rationalLift (rational P Q r j i)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set ι := Sum.inr ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inr_injective.injOn
  let := ht.fintype
  let bound : (ℕ × Bool) ⊕ ι → ℕ := Sum.elim (fun z => z.1+1) j
  let N := hs.toFinset.sup bound
  have hN (x) (hx : x ∈ s) : bound x ≤ N :=
    Finset.le_sup (f:=bound) (hs.mem_toFinset.mpr hx)
  let e : s ⊕ κ → Index t κ N := Sum.elim (fun z => match z with
    | ⟨Sum.inl (n,b),hn⟩ => some (Sum.inr (⟨n,hN _ hn⟩,b))
    | ⟨Sum.inr i,hi⟩ => some (Sum.inl (Sum.inl ⟨i,hi⟩)))
    (fun a => some (Sum.inl (Sum.inr a)))
  have he : Function.Injective e := by
    let decode : Index t κ N → Option (((ℕ × Bool) ⊕ ι) ⊕ κ) :=
      Option.map (Sum.elim
        (Sum.elim (fun i => Sum.inl (Sum.inr i.val)) Sum.inr)
        (fun z => Sum.inl (Sum.inl (z.1.val,z.2))))
    let f : s ⊕ κ → ((ℕ × Bool) ⊕ ι) ⊕ κ := Sum.map Subtype.val id
    have hf : Function.Injective f :=
      Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩
    have hdecode (x : s ⊕ κ) : decode (e x)=some (f x) := by
      rcases x with ⟨⟨n,b⟩|i,hi⟩ | a <;> rfl
    intro x y h
    apply hf
    exact Option.some.inj ((hdecode x).symm.trans ((congrArg decode h).trans (hdecode y)))
  have h := compatible_stages P Q hP hPQ (fun i : t => r i.val) (fun i : t => j i.val)
    (fun i => hr i.val) (hinj.comp Subtype.val_injective)
    (fun i => hne i.val) (fun i => hj i.val)
    (by
      rintro n ⟨i,hi⟩ a ha
      exact hc n ⟨i.val,hi⟩ a.val ha)
    v hv hz hlin N
  apply SeedInvariantScalars.independent_of_joint v
  convert h.comp e he using 1
  funext z
  rcases z with ⟨⟨n,b⟩|i,hi⟩ | a
  · rfl
  · change rationalLift (U (r i-1) (j i)) =
      rationalLift (stage (P 0) (Q 0) (fun i : t => r i.val) (fun i : t => j i.val) N ⟨i,hi⟩)
    rw [stage,if_pos (show j i ≤ N from hN _ hi)]
  · rfl

theorem joint_odd {ι κ : Type*} [Finite κ]
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,0 < j i)
    (hc : Compatible P Q r j)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (rational P Q r j i))
        (fun k => rationalLift (v k))) := by
  have hm : Set.range (fun i => rationalLift (v i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField v) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem v i⟩,rfl⟩
  exact (OddDigitLaw.independent_of_linearIndependent v hv hlin).sumElim_of_tower
    (S:=SeedInvariantScalars.extendedField v) hm
    (over_odd P Q hP hPQ r j hr hinj hne hj hc v hv hz hlin)

/-- A pair of reference rows at every positive index and one other row
per remaining exponent, as actual series. -/
def ordinaryFamily {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) : (ℕ × Bool) ⊕ ι → L :=
  Sum.elim (fun z => series (ordinaryCompanion (if z.2 then P z.1 else Q z.1) (z.1+1)))
    (fun i => series (ordinaryCompanion (r i) (j i)))

theorem ordinaryFamily_eq {ι : Type*} (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r j : ι → ℕ) (hr : ∀ i,3 ≤ r i) :
    ordinaryFamily P Q r j = fun i => rationalLift (rational P Q r j i) := by
  funext z
  rcases z with ⟨n,b⟩ | i
  · have hp := hP n
    have hpq := hPQ n
    cases b <;> simp [ordinaryFamily,rational,pair,CompanionBlocks.pair,U,lift_mk,
      Nat.sub_add_cancel (by omega : 1 ≤ P n),Nat.sub_add_cancel (by omega : 1 ≤ Q n)]
  · simp only [ordinaryFamily,rational,Sum.elim_inr,U,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)]

/-- Arbitrarily varying pairs at all positive indices and
one individually chosen companion at every other selected exponent. -/
theorem rotating_pairs {ι : Type*}
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,0 < j i)
    (hc : Compatible P Q r j) :
    AlgebraicIndependent (field seeds) (ordinaryFamily P Q r j) := by
  rw [ordinaryFamily_eq P Q hP hPQ r j hr]
  let v : Empty → ℚ⟦X⟧ := fun i => nomatch i
  exact (joint_odd P Q hP hPQ r j hr hinj hne hj hc v
    (fun i => nomatch i) (fun i => nomatch i) linearIndependent_empty_type).comp
    Sum.inl Sum.inl_injective

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := L) fun _ => rfl

/-- Joint independence with the values of every ordinary and signed
seed of exponent at least three over the original rational function field. -/
theorem rotating_pairs_and_all_seeds {ι : Type*}
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,0 < j i)
    (hc : Compatible P Q r j) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (ordinaryFamily P Q r j)
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _
    (rotating_pairs P Q hP hPQ r j hr hinj hne hj hc)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating


-- SOURCE: BinomialPowerSums/CompanionBlocksSignedExtension.lean

/-!
# Extending every finite independent block of signed harmonic velocities

The initial determinant need not use consecutive coefficients. Extract
an invertible minor from the given finite independent family, sort its
columns, and continue with higher indices. The exponential rates remain
strictly increasing, so the Schur complement argument applies again.
This permits arbitrarily many successive extensions.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.SignedExtension

open Finset Filter PowerSeries SignedHarmonicDigits OddHarmonicRank HarmonicRank
open scoped Topology PowerSeries
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- A coefficient minor witnessing independence always exists. The
increasing index sequence is defined on all naturals for subsequent use. -/
theorem coefficient_minor {m : ℕ} (w : Fin m → ℚ⟦X⟧) (hw : LinearIndependent ℚ w) :
    ∃ c : ℕ → ℕ, StrictMono c ∧
      Matrix.det (fun i j : Fin m => -((coeff (c j.val) (w i):ℚ):ℝ)) ≠ 0 := by
  classical
  let u : ℕ → Fin m → ℚ := fun n i => -coeff n (w i)
  have hspan : Submodule.span ℚ (Set.range u) = ⊤ := by
    by_contra h
    obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    let b := Pi.basisFun ℚ (Fin m)
    let a : Fin m → ℚ := fun i => l (b i)
    have he (v : Fin m → ℚ) : ∑ i,v i*a i=l v := by
      simpa only [map_sum,map_smul,smul_eq_mul,b,a,Pi.basisFun_repr] using
        congrArg l (b.sum_repr v)
    have hz : ∑ i,a i • w i=0 := by
      ext n
      have h0 : l (u n)=0 := hker (Submodule.subset_span (Set.mem_range_self n))
      rw [← he] at h0
      simpa only [u,map_sum,coeff_smul,smul_eq_mul,map_zero,neg_mul,
        Finset.sum_neg_distrib,neg_eq_zero,mul_comm] using h0
    have ha := Fintype.linearIndependent_iff.mp hw a hz
    apply hl
    apply LinearMap.ext
    intro v
    rw [← he]
    simp only [ha,mul_zero,Finset.sum_const_zero,LinearMap.zero_apply]
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℚ u
  let : Finite κ := hli.finite
  let := Fintype.ofFinite κ
  let S : Finset ℕ := univ.image a
  have hcard : S.card=m := by
    have h := finrank_span_eq_card hli
    rw [hsp,hspan] at h
    rw [show S=univ.image a by rfl,card_image_of_injective _ ha,card_univ]
    simpa using h.symm
  let e : Fin m → ℕ := S.orderEmbOfFin hcard
  have hm : StrictMono e := (S.orderEmbOfFin hcard).strictMono
  have hex (i : Fin m) : ∃ y,a y=e i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard i)
    exact ⟨j,hj⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    apply hm.injective
    rw [← hf,← hf,hij]
  let N := S.sup id
  let c : ℕ → ℕ := fun n => if h : n<m then e ⟨n,h⟩ else N+n+1
  have hc (i : Fin m) : c i.val=e i := dif_pos i.isLt
  have hmono : StrictMono c := by
    intro i j hij
    dsimp only [c]
    split_ifs with hi hj hj
    · exact hm (show (⟨i,hi⟩ : Fin m) < ⟨j,hj⟩ from hij)
    · have hle : e ⟨i,hi⟩ ≤ N := Finset.le_sup (f:=id)
        (Finset.orderEmbOfFin_mem S hcard ⟨i,hi⟩)
      omega
    · omega
    · omega
  let A : Matrix (Fin m) (Fin m) ℚ := fun i j => -coeff (c j.val) (w i)
  have hl : LinearIndependent ℚ A.col := by
    have he : A.col=(u ∘ a) ∘ f := by
      funext j i
      change -coeff (c j.val) (w i) = -coeff (a (f j)) (w i)
      rw [hc,hf]
    rw [he]
    exact hli.comp f hinj
  have hd : A.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hl))
  refine ⟨c,hmono,?_⟩
  have hdet : (A.det : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [show (A.det : ℝ)=(Rat.castHom ℝ) A.det by rfl, RingHom.map_det] at hdet
  have he : (Rat.castHom ℝ).mapMatrix A =
      (fun i j : Fin m => -((coeff (c j.val) (w i):ℚ):ℝ)) := by
    ext i j
    exact Rat.cast_neg _
  rw [he] at hdet
  exact hdet

private theorem coefficient_limit (k : ℕ) :
    Tendsto (fun s : ℕ => -((coeff k (halfReduced s) : ℚ) : ℝ) /
      (peak (2*k+1) : ℝ)^s) atTop
      (𝓝 (-(OddHarmonicRank.leading k*(peak (2*k+1) : ℝ)))) := by
  have hp : (peak (2*k+1) : ℝ) ≠ 0 := by
    exact_mod_cast (peak_pos (2*k+1)).ne'
  have h := ((OddHarmonicRank.quotient_limit k).mul_const (peak (2*k+1) : ℝ)).neg
  convert h using 1
  funext s
  rw [halfReduced_eq,pow_succ]
  field_simp [hp]

/-- A fixed independent family admits a uniform extension by every
increasing tuple of the requested size above one threshold. -/
theorem extend {m : ℕ} (s : Fin m → ℕ)
    (hs : LinearIndependent ℚ (fun i => halfReduced (s i))) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      LinearIndependent ℚ (fun z : Fin m ⊕ Fin n => halfReduced (Sum.elim s t z)) := by
  obtain ⟨c,hc,hdet⟩ := coefficient_minor _ hs
  let f : ℕ → ℕ → ℝ := fun k x => -((coeff (c k) (halfReduced x) : ℚ) : ℝ)
  let ρ : ℕ → ℝ := fun k => (peak (2*c k+1) : ℝ)
  let a : ℕ → ℝ := fun k => -(OddHarmonicRank.leading (c k)*ρ k)
  have hρ : StrictMono ρ := by
    intro i j hij
    change (peak (2*c i+1) : ℝ) < peak (2*c j+1)
    exact_mod_cast peak_strictMonoOn (by change 1 ≤ 2*c i+1; omega)
      (by change 1 ≤ 2*c j+1; omega) (by have := hc hij; omega : 2*c i+1 < 2*c j+1)
  have hρpos (k : ℕ) : 0 < ρ k := by
    change (0 : ℝ) < peak (2*c k+1)
    exact_mod_cast peak_pos (2*c k+1)
  have hapos (k : ℕ) : 0 < a k :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (OddHarmonicRank.leading_neg _) (hρpos k))
  obtain ⟨N,hN⟩ := DiscreteChebyshev.uniform_extension f ρ a hρ hρpos hapos
    (fun k => coefficient_limit (c k)) m n s hdet
  refine ⟨N,fun t ht hT => ?_⟩
  let P : ℚ⟦X⟧ →ₗ[ℚ] (ℕ → ℝ) :=
    LinearMap.pi fun k => -((Algebra.linearMap ℚ ℝ).comp (coeff (c k)))
  apply LinearIndependent.of_comp P
  exact (hN t ht hT).restrict_scalars' ℚ

end
end BinomialPowerSums.Coincident.CompanionBlocks.SignedExtension


-- SOURCE: BinomialPowerSums/CompanionBlocksSignedBatches.lean

/-!
# Arbitrary successive finite blocks of signed exponents

A threshold depending on the length and maximum of the old tuple and
the length of the new one suffices. No spacing is required *within*
a block. A sequence of blocks of arbitrary positive lengths starting
with at most six terms is admissible when each new block starts above
the corresponding threshold.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.SignedExtension

open SignedHarmonicDigits
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem uniform_extend (m M n : ℕ) :
    ∃ N : ℕ,∀ s : Fin m → ℕ,(∀ i,s i ≤ M) →
      LinearIndependent ℚ (fun i => halfReduced (s i)) →
      ∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
        LinearIndependent ℚ (fun z : Fin m ⊕ Fin n => halfReduced (Sum.elim s t z)) := by
  classical
  let A := Fin m → Fin (M+1)
  have h (a : A) : ∃ N : ℕ,
      LinearIndependent ℚ (fun i => halfReduced (a i).val) →
      ∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
        LinearIndependent ℚ (fun z : Fin m ⊕ Fin n =>
          halfReduced (Sum.elim (fun i => (a i).val) t z)) := by
    by_cases ha : LinearIndependent ℚ (fun i => halfReduced (a i).val)
    · obtain ⟨N,hN⟩ := extend (fun i => (a i).val) ha n
      exact ⟨N,fun _ => hN⟩
    · exact ⟨0,fun hl => (ha hl).elim⟩
  choose f hf using h
  refine ⟨Finset.univ.sup f,?_⟩
  intro s hs hl t ht hN
  let a : A := fun i => ⟨s i,Nat.lt_succ_of_le (hs i)⟩
  exact hf a hl t ht (fun i => (Finset.le_sup (f:=f) (Finset.mem_univ a)).trans (hN i))

/-- The cutoff is for the shifted signed parameter (exponent minus one). -/
def cutoff (m M n : ℕ) : ℕ := (uniform_extend m M n).choose

/-- The first `b 0` exponents are free. Each subsequent block begins
above the cutoff for the preceding prefix and the next block length. -/
def Spacing (b e : ℕ → ℕ) : Prop :=
  ∀ k,cutoff (b k) (e (b k-1)) (b (k+1)-b k) < e (b k)

/-- Independence of the signed velocities up to every block boundary. -/
theorem prefixes (b e : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hmin : ∀ i,4 ≤ e i) (hgap : Spacing b e) (k : ℕ) :
    LinearIndependent ℚ (fun i : Fin (b k) => halfReduced (e i.val-1)) := by
  have hs : StrictMono (fun i => e i-1) := by
    intro i j hij
    have := he hij
    have := hmin i
    dsimp
    omega
  induction k with
  | zero =>
    apply SignedPrescribed.reduced_at_most_six hfirst (fun i => e i.val-1)
    · exact hs.injective.comp Fin.val_injective
    · intro i
      have := hmin i.val
      omega
  | succ k ih =>
    let m := b k
    let n := b (k+1)-b k
    let s : Fin m → ℕ := fun i => e i.val-1
    let t : Fin n → ℕ := fun i => e (m+i.val)-1
    have hbound (i : Fin m) : s i ≤ e (b k-1) := by
      have h : i.val < b k := i.isLt
      exact (Nat.sub_le _ _).trans (he.monotone (by omega))
    have ht : StrictMono t := by
      intro i j hij
      exact hs (Nat.add_lt_add_left hij m)
    have hN (i : Fin n) : cutoff m (e (b k-1)) n ≤ t i := by
      have hlo : e (b k) ≤ e (m+i.val) := he.monotone (Nat.le_add_right _ _)
      have hcut : cutoff m (e (b k-1)) n < e (b k) := hgap k
      dsimp only [t]
      omega
    have h := (uniform_extend m (e (b k-1)) n).choose_spec s hbound ih t ht hN
    have hmn : m+n=b (k+1) := Nat.add_sub_of_le (hb.monotone (Nat.le_succ k))
    let E : Fin m ⊕ Fin n ≃ Fin (b (k+1)) := finSumFinEquiv.trans (finCongr hmn)
    apply (linearIndependent_equiv E).mp
    have heq : (fun i : Fin (b (k+1)) => halfReduced (e i.val-1)) ∘ E =
        (fun z : Fin m ⊕ Fin n => halfReduced (Sum.elim s t z)) := by
      funext z
      cases z <;> simp [E,s,t]
    rw [heq]
    exact h

theorem independent (b e : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hmin : ∀ i,4 ≤ e i) (hgap : Spacing b e) :
    LinearIndependent ℚ (fun i => halfReduced (e i-1)) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let k := s.sup id+1
  have hlt (i : s) : i.val < b k := by
    have h : i.val ≤ s.sup id := Finset.le_sup (f:=id) i.property
    exact lt_of_lt_of_le (Nat.lt_succ_of_le h) (hb.id_le k)
  let a : s → Fin (b k) := fun i => ⟨i.val,hlt i⟩
  have ha : Function.Injective a := fun i j hij => Subtype.ext (congrArg Fin.val hij)
  exact (prefixes b e hb hfirst he hmin hgap k).comp a ha

/-- Prescribe the first block exactly and an arbitrary infinite set of
allowed choices at each later position. The spacing conditions are
simultaneously attainable for every increasing boundary sequence. -/
theorem realize (b : ℕ → ℕ) (hb : StrictMono b) (hb0 : 0 < b 0)
    (a : Fin (b 0) → ℕ) (ha : StrictMono a) (hmin : ∀ i,4 ≤ a i)
    (T : ℕ → Set ℕ) (hT : ∀ n,(T n).Infinite) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ (∀ i,4 ≤ e i) ∧ Spacing b e ∧
      (∀ i : Fin (b 0),e i.val=a i) ∧ ∀ n,b 0 ≤ n → e n ∈ T n := by
  classical
  have hx (n N : ℕ) : ∃ x ∈ T n,N < x := (hT n).exists_gt N
  choose nextVal hmem hgt using hx
  let length : ℕ → ℕ := fun m => b (Function.invFun b m+1)-m
  let bound : ℕ → ℕ → ℕ := fun n x => max x (cutoff n x (length n))
  let step : ℕ → ℕ → ℕ := fun n x =>
    if h : n+1 < b 0 then a ⟨n+1,h⟩ else nextVal (n+1) (bound (n+1) x)
  let e : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (a ⟨0,hb0⟩) step
  have hstep (n : ℕ) : e (n+1)=step n (e n) := rfl
  have hinit (n : ℕ) (hn : n < b 0) : e n=a ⟨n,hn⟩ := by
    cases n with
    | zero => rfl
    | succ n => rw [hstep]; exact dif_pos hn
  have hlater (n : ℕ) (hn : b 0 ≤ n+1) :
      e (n+1) ∈ T (n+1) ∧ bound (n+1) (e n) < e (n+1) := by
    rw [hstep,show step n (e n)=nextVal (n+1) (bound (n+1) (e n)) from dif_neg (not_lt.mpr hn)]
    exact ⟨hmem _ _,hgt _ _⟩
  have hm : StrictMono e := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n+1 < b 0
    · rw [hinit n (by omega),hinit _ hn]
      exact ha (show (⟨n,_⟩ : Fin (b 0)) < ⟨n+1,hn⟩ from Nat.lt_succ_self n)
    · exact lt_of_le_of_lt (le_max_left _ _) (hlater n (le_of_not_gt hn)).2
  refine ⟨e,hm,fun i => (hmin ⟨0,hb0⟩).trans (hm.monotone (Nat.zero_le i)),
    ?_,fun i => hinit i.val i.isLt,?_⟩
  · intro k
    have hlen : length (b k)=b (k+1)-b k := by
      simp only [length,Function.leftInverse_invFun hb.injective k]
    have hk := hb.monotone (Nat.zero_le k)
    have h := (hlater (b k-1) (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b k)] at h
    rw [← hlen]
    exact lt_of_le_of_lt (le_max_right _ _) h
  · rintro (_|n) hn
    · omega
    · exact (hlater n hn).1

end
end BinomialPowerSums.Coincident.CompanionBlocks.SignedExtension


-- SOURCE: BinomialPowerSums/CompanionBlocksRotatingMixed.lean

/-!
# Varying ordinary pairs with infinitely many prescribed signed rows

The changing ordinary references preserve all finite independent odd
invariants with zero constant coefficient. Consequently the signed
recovery also applies with changing ordinary pairs.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Mixed

variable {σ τ : Type*}

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits SignedPrescribed
open PrescribedMixed SignedExtension
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ

variable (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r d : σ → ℕ) (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i) (hc : Compatible P Q r d)

private theorem independent_sum_left_replace {K A ι κ : Type*}
    [CommRing K] [CommRing A] [Algebra K A]
    {x y : ι → A} (v : κ → A) (hxy : ∀ i,x i=y i)
    (h : AlgebraicIndependent K (Sum.elim x v)) :
    AlgebraicIndependent K (Sum.elim y v) := by
  have he : x=y := funext hxy
  rw [← he]
  exact h

private theorem actual_signed_row (r k : ℕ) (hr : 1 ≤ r) :
    rationalLift (HalfBlocks.row (r-1) k)=series (alternatingCompanion r k) := by
  change (liftQ (mk (alternatingCompanion (r-1+1) k)) : L)=_
  rw [Nat.sub_add_cancel hr]
  exact lift_mk (alternatingCompanion r k)

private theorem supported (i : (ℕ × Bool) ⊕ σ) :
    Supported HalfBlocks.m 0 (rationalLift (rational P Q r d i)) := by
  rcases i with ⟨n,b⟩ | i
  · cases b <;> exact CrossConstants.ordinary_supported_half _ _
  · exact CrossConstants.ordinary_supported_half _ _

include hP hPQ hr hinj hne hd hc

private theorem reduced_joint_from_differences {ι : Type*} [Finite ι]
    (s : ℕ) (t : ι → ℕ)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (parameters s t i)))
        (ordinaryFamily P Q r d)) := by
  rw [ordinaryFamily_eq P Q hP hPQ r d hr]
  let w := rational P Q r d
  have h := joint_odd P Q hP hPQ r d hr hinj hne hd hc
    (differences s t) (differences_law s t) (differences_zero s t) hlin
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (differences s t i))
        (fun i ↦ rationalLift (w i))) := by
    convert h.comp (Equiv.sumComm ι ((ℕ × Bool) ⊕ σ))
      (Equiv.sumComm ι ((ℕ × Bool) ⊕ σ)).injective using 1
    funext z
    cases z <;> rfl
  have hdiff := SeedInvariantScalars.independent_of_joint w hswap
  have hred := relative_reduced_family w
    (supported P Q r d) s t hdiff
  have hOrd : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (w i)) :=
    h.comp Sum.inl Sum.inl_injective
  have hm : Set.range (fun i ↦ rationalLift (w i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
  exact hOrd.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hred

/-- Relative variable-index signed recovery retains the entire ordinary
tower, including its repeated exponents. -/
private theorem joint_from_differences {ι : Type*} [Finite ι]
    (s : ℕ) (t : ι → ℕ) (j : Option ι → ℕ)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (parameters s t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (parameters s t i) (j i)))
        (ordinaryFamily P Q r d)) := by
  have h := reduced_joint_from_differences P Q hP hPQ r d hr hinj hne hd hc s t hlin
  rw [ordinaryFamily_eq P Q hP hPQ r d hr] at h ⊢
  apply variable_companions_joint_invariants (parameters s t) j
    (by rintro (_|i); exact hs; exact ht i) hj hjs (rational P Q r d) ?_
    h
  intro k hk i
  rcases i with ⟨n,b⟩ | i
  · cases b <;> exact CrossConstants.ordinary_weighted_half_constant _ _ k hk
  · exact CrossConstants.ordinary_weighted_half_constant _ _ k hk

/-- An actual finite signed quotient certificate suffices for variable
indices jointly with all repeated ordinary blocks. -/
private theorem joint_of_reduced {n : ℕ}
    (s j : Fin n → ℕ) (hs : ∀ i,2 ≤ s i)
    (hj : ∀ i,0 < j i) (hjs : ∀ i,j i < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
        (ordinaryFamily P Q r d)) := by
  classical
  cases n with
  | zero =>
    have ho := rotating_pairs P Q hP hPQ r d hr hinj hne hd hc
    convert ho.comp (Equiv.emptySum (Fin 0) ((ℕ × Bool) ⊕ σ))
      (Equiv.emptySum (Fin 0) ((ℕ × Bool) ⊕ σ)).injective using 1
    funext z
    cases z with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  | succ n =>
    let jo : Option (Fin n) → ℕ := fun o ↦ o.elim (j 0) (fun i ↦ j i.succ)
    have h := joint_from_differences P Q hP hPQ r d hr hinj hne hd hc (s 0)
      (fun i : Fin n ↦ s i.succ) jo (hs 0) (fun i ↦ hs i.succ)
      (by rintro (_|i); exact hj 0; exact hj i.succ)
      (by rintro (_|i); exact hjs 0; exact hjs i.succ)
      (differences_of_reduced_independence s hlin)
    let e := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl ((ℕ × Bool) ⊕ σ))
    convert h.comp e e.injective using 1
    funext z
    cases z with
    | inl i => refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
    | inr i => rfl

/-- The actual-exponent form of variable-index recovery. The conversion
acts on the signed values before the independent families are joined. -/
theorem actual_joint_of_reduced {n : ℕ}
    (e j : Fin n → ℕ) (he : ∀ i,3 ≤ e i)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) := by
  have h := joint_of_reduced P Q hP hPQ r d hr hinj hne hd hc (fun i ↦ e i-1) j
    (fun i ↦ by have := he i; omega) hj
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := he i; omega : 1 ≤ e i)] using hje i)
    hlin
  apply independent_sum_left_replace (ordinaryFamily P Q r d) ?_ h
  intro i
  exact actual_signed_row (e i) (j i) (by have := he i; omega)

/-- No finiteness restriction on either sign. -/
theorem arbitrary_of_reduced
    (e j : τ → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i => halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set τ := Sum.inl ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inl_injective.injOn
  let := ht.fintype
  let n := Fintype.card t
  let E : t ≃ Fin n := Fintype.equivFin _
  let a : Fin n → τ := Subtype.val ∘ E.symm
  have ha : Function.Injective a := Subtype.val_injective.comp E.symm.injective
  have h := actual_joint_of_reduced P Q hP hPQ r d hr hinj hne hd hc (e ∘ a) (j ∘ a)
    (fun i => by have := hj (a i); have := hje (a i); dsimp; omega)
    (fun i => hj (a i)) (fun i => hje (a i)) (hlin.comp a ha)
  let f : s → Fin n ⊕ ((ℕ × Bool) ⊕ σ) := fun z => match z with
    | ⟨Sum.inl i,hi⟩ => Sum.inl (E ⟨i,hi⟩)
    | ⟨Sum.inr i,_⟩ => Sum.inr i
  have hf : Function.Injective f := by
    have hdecode (x : s) : Sum.map a id (f x)=x.val := by
      rcases x with ⟨i|i,hi⟩
      · simp [a,f]
      · rfl
    intro x y hxy
    apply Subtype.ext
    rw [← hdecode x,← hdecode y,hxy]
  convert h.comp f hf using 1
  funext z
  rcases z with ⟨i|i,hi⟩
  · simp [a,f]
  · rfl

/-- Arbitrary consecutive batches after an initial block of up to six
terms. The separation thresholds depend only on the signed exponents
and the block lengths. -/
theorem batches
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) :=
  arbitrary_of_reduced P Q hP hPQ r d hr hinj hne hd hc e j hj hje
    (SignedExtension.independent b e hb hfirst he
      (fun i => by have := hj i; have := hje i; omega) hgap)

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Mixed


-- SOURCE: BinomialPowerSums/CompanionBlocksSignedPairs.lean

/-!
# Later signed pairs over all ordinary deformations

The ordinary rows are integral throughout the moving half-prime window
at every index, even outside their recurrence ranges. We use this larger
coefficient field in the signed cancelling-combination argument. It also
contains all earlier admissible signed jets and all seed derivatives.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.SignedPairs

open Filter PowerSeries PrimeJet SharedPrime CompanionJets HalfBlocks HarmonicDigits
open Companions (alternatingCompanion)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "L" => LaurentSeries ℂ

def base (j : ℕ) : Set L :=
  (seeds ∪ earlier (.alternating 0) j) ∪ {z | ∃ s i,rationalLift (U s i)=z}

theorem base_mono {j k : ℕ} (hjk : j ≤ k) : base j ⊆ base k := by
  rintro y ((h | ⟨f,i,u,hu,hi,d,rfl⟩) | hv)
  · exact .inl (.inl h)
  · refine .inl (.inr ⟨f,i,u,hu,hi.trans_le ?_,d,rfl⟩)
    rcases hjk.eq_or_lt with rfl|h
    · exact le_rfl
    · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩))
  · exact .inr hv

theorem signed_mem {r i j : ℕ} (hr : 3 ≤ r) (hi : i < r/2) (hij : i < j) :
    series (alternatingCompanion r i) ∈ base j := by
  obtain ⟨a,rfl⟩ : ∃ a,r=a+3 := ⟨r-3,by omega⟩
  let k : Fin (Label.alternating a).width := ⟨i,hi⟩
  exact .inl (.inr ⟨_,k,_,companion_row _ _,
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hij⟩),0,rfl⟩)

private theorem raise_support {a b : ℕ} (hab : a ≤ b) {z : L}
    (h : Supported edge a z) : Supported edge b z := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨x,?_,rfl⟩
  intro d
  filter_upwards [hx d] with p hp pp hd n hn
  exact (hp pp hd n hn).trans (by unfold allowance; split <;> omega)

theorem supported (j : ℕ) (hj : 2 ≤ j) : ∀ z ∈ base j, Supported edge (2*j-3) z := by
  rintro z (hz|⟨s,i,rfl⟩)
  · exact earlier_sharp j hj z hz
  · refine ⟨U s i,?_,rfl⟩
    intro d
    filter_upwards [eventually_gt_atTop (2*d+4)] with p hp hprime _ n hn
    change n ≤ (p+1)/2+d at hn
    rw [before s i hprime (by omega)]
    exact Nat.zero_le _

/-- A higher pair can be adjoined over any field generated by values
within the half-prime allowance, including all harmonic velocities. -/
theorem pair_over_supported {s t j : ℕ} (hs : 3 ≤ s) (hst : s < t)
    (hj : 2 ≤ j) (hj' : j < (s+1)/2)
    (V : Set L) (hv : ∀ z ∈ V,Supported edge (2*j-3) z) :
    AlgebraicIndependent (field V)
      ![series (alternatingCompanion (s+1) j),series (alternatingCompanion (t+1) j)] := by
  let W := V ∪ {rationalLift (H s),rationalLift (H t)}
  have hw : ∀ z ∈ W, Supported edge (2*j-3) z := by
    rintro z (hz|hz)
    · exact hv z hz
    apply raise_support (by omega : 1 ≤ 2*j-3)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨_,H_support s 0,rfl⟩
    · exact ⟨_,H_support t 0,rfl⟩
  have h₁ := cross_jump hs hst hj hj' (has_slope _ _ (by omega) (by omega))
      (has_slope _ _ (by omega) (by omega))
  have h₂ := cross_supported hs hst hj hj'
  have hpair : AlgebraicIndependent (field W)
      ![rationalLift (cross s t j),rationalLift (row t j)] := by
    apply SharedPrime.pair (h₁.over_field (tendsto_front _) hw)
    apply over_adjoin
    apply (row_jump (hs.trans hst.le) hj (by omega : j < (t+1)/2)).over_field
      (tendsto_front _)
    rintro z (hz|hz)
    · exact raise_support (by omega : 2*j-3 ≤ 2*j-2) (hw z hz)
    rw [Set.mem_singleton_iff] at hz
    exact ⟨_,h₂,hz.symm⟩
  let y := ![rationalLift (row s j),rationalLift (row t j)]
  let B := field W
  let A := Algebra.adjoin B (Set.range y)
  have hm {u : L} (hu : u ∈ B) : u ∈ A := A.algebraMap_mem (⟨_,hu⟩ : B)
  have hc (c : ℚ) : rationalLift (C c) ∈ A := by
    rw [rationalLift_C]
    exact hm (SubfieldClass.ratCast_mem B c)
  have hs' : rationalLift (H s) ∈ A := hm (IntermediateField.subset_adjoin _ _
    (Set.mem_union_right _ (Set.mem_insert _ _)))
  have ht' : rationalLift (H t) ∈ A := hm (IntermediateField.subset_adjoin _ _
    (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hu : rationalLift (row s j) ∈ A := Algebra.subset_adjoin (Set.mem_range_self (f:=y) 0)
  have ht : rationalLift (row t j) ∈ A := Algebra.subset_adjoin (Set.mem_range_self (f:=y) 1)
  have hi : AlgebraicIndependent B y := by
    apply independent_of_mem_adjoin hpair
    intro i
    fin_cases i
    · change rationalLift (cross s t j) ∈ A
      simp only [cross,map_sub,map_mul]
      exact A.sub_mem (A.mul_mem (hc _) (A.mul_mem hu ht'))
        (A.mul_mem (hc _) (A.mul_mem ht hs'))
    · exact ht
  have hle : field V ≤ B := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let B' := IntermediateField.extendScalars hle
  have he : AlgebraicIndependent B' y := hi
  rw [← lift_mk,← lift_mk]
  exact he.restrictScalars (algebraMap (field V) B').injective

/-- Arbitrary distinct later indices, with a freely chosen admissible
pair at each such index, coexist over the full first-stage base. -/
theorem tower {ι : Type} (k : ℕ) (hk : 0 < k) (S T J : ι → ℕ)
    (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i) (hinj : Function.Injective J)
    (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field (base (k+1))) (towerRows S T J) := by
  refine independent_by_rank (κ:=Fin 2) J hinj
    (fun i a => towerRows S T J (i,a)) (field (base (k+1)))
    (fun i => field (base (J i))) ?_ ?_ ?_
  · exact fun i => IntermediateField.adjoin.mono _ _ _ (base_mono (hJ i))
  · intro i
    have he : (fun a => towerRows S T J (i,a)) =
        ![series (alternatingCompanion (S i+4) (J i)),
          series (alternatingCompanion (T i+4) (J i))] := by
      funext a
      fin_cases a <;> rfl
    rw [he]
    have hj : 2 ≤ J i := by have := hJ i; omega
    exact pair_over_supported (s:=S i+3) (t:=T i+3) (by omega)
      (Nat.add_lt_add_right (hst i) 3) hj (hw i) _ (supported (J i) hj)
  · intro i a ha q
    apply IntermediateField.subset_adjoin
    have hw' := hw a
    have hs' := hst a
    fin_cases q
    · exact signed_mem (r:=S a+4) (i:=J a) (by omega) hw' ha
    · exact signed_mem (r:=T a+4) (i:=J a) (by omega) (by omega) ha

end
end BinomialPowerSums.Coincident.CompanionBlocks.SignedPairs


-- SOURCE: BinomialPowerSums/CompanionBlocksRotatingAll.lean

/-!
# Mixed towers with changing ordinary and signed pairs

The initial signed family may be any six admissible exponents, or
infinitely many batches separated at their boundaries. Above a common
bound for its indices, independently chosen pairs are admitted at each
subsequent signed level.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Mixed

open PowerSeries PrimeJet SharedPrime CompanionJets HarmonicDigits
open SignedHarmonicDigits SignedExtension SignedPrescribed
open Companions (alternatingCompanion)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "L" => LaurentSeries ℂ
local instance rotatingSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance rotatingSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ => rfl

variable {σ : Type*} {ι : Type}
variable (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r d : σ → ℕ) (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i) (hc : Compatible P Q r d)

include hP hPQ hr in
theorem append_pairs {τ : Type*}
    (e j : τ → ℕ)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hbase : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)))
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d))) := by
  have hle : field seeds ≤ field (SignedPairs.base (k+1)) :=
    IntermediateField.adjoin.mono _ _ _ (fun _ h => .inl (.inl h))
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (HalfBlocks.towerRows S T J) :=
    SignedPairs.tower k hk S T J hst hJ hinjJ hw
  have hmem (i) : ordinaryFamily P Q r d i ∈ SignedPairs.base (k+1) := by
    rw [ordinaryFamily_eq P Q hP hPQ r d hr]
    apply Or.inr
    rcases i with ⟨n,b⟩ | i
    · cases b
      · exact ⟨Q n-1,n+1,rfl⟩
      · exact ⟨P n-1,n+1,rfl⟩
    · exact ⟨r i-1,d i,rfl⟩
  apply hbase.sumElim_of_tower (S:=E) _ htail
  rintro _ ⟨(i|i),rfl⟩
  · have hi : series (alternatingCompanion (e i) (j i)) ∈
        field (SignedPairs.base (k+1)) :=
      IntermediateField.subset_adjoin _ _
        (SignedPairs.signed_mem (by have := hj i; have := hje i; omega)
          (hje i) (by have := hjk i; omega))
    exact ⟨⟨_,hi⟩,rfl⟩
  · have hi : ordinaryFamily P Q r d i ∈ field (SignedPairs.base (k+1)) :=
      IntermediateField.subset_adjoin _ _ (hmem i)
    exact ⟨⟨_,hi⟩,rfl⟩

include hP hPQ hr hinj hne hd hc

/-- Up to six distinct signed exponents at independently prescribed
positive admissible indices coexist with the full varying ordinary family.
The ordinary and signed exponent sets need not be disjoint. -/
theorem at_most_six {n : ℕ} (hn : n ≤ 6)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hj i; have := hje i; omega
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hmin i
    have hk := hmin k
    change e i-1=e k-1 at hik
    omega
  exact actual_joint_of_reduced P Q hP hPQ r d hr hinj hne hd hc e j
    (fun i ↦ by have := hmin i; omega) hj hje
    (reduced_at_most_six hn (fun i ↦ e i-1) hei (fun i ↦ by have := hmin i; omega))

/-- Up to six distinct signed base exponents with individual admissible
indices, followed by arbitrary admissible signed pairs. -/
theorem with_pairs {n : ℕ} (hn : n ≤ 6)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d))) :=
  append_pairs P Q hP hPQ r d hr e j hj hje
    (at_most_six P Q hP hPQ r d hr hinj hne hd hc hn e j he hj hje)
    k hk hjk S T J hst hJ hinjJ hw

theorem batches_with_pairs
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d))) :=
  append_pairs P Q hP hPQ r d hr e j hj hje
    (batches P Q hP hPQ r d hr hinj hne hd hc b e j hb hfirst he hgap hj hje)
    k hk hjk S T J hst hJ hinjJ hw

/-- Joint independence over the original rational function field with
every signed and ordinary seed, plus the tower of later signed pairs. -/
theorem batches_with_pairs_and_all_seeds
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (batches_with_pairs P Q hP hPQ r d hr hinj hne hd hc b e j hb hfirst he hgap
      hj hje k hk hjk S T J hst hJ hinjJ hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Mixed


-- SOURCE: BinomialPowerSums/CompanionBlocksGerms.lean

/-!
# Rational value fields for the simultaneous infinite mixed families

Every finite family of rational linear combinations of the mixed
canonical sequences, with arbitrary changes in finite prefixes, has
a pure transcendence basis of size equal to its rational germ rank.
Both inclusion and equality of fields reduce to the corresponding
linear questions on germ spans.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Germs

open CompanionJets Companions RationalGermDerivativeFields MixedCompanionGermFields
open SignedExtension
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance valueFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

local instance valueFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

variable {σ : Type*} {τ : Type}
    (P Q : ℕ → ℕ) (r d : σ → ℕ) (e j : ℕ → ℕ) (S T J : τ → ℕ)

/-- The varying pairs of both signs, individual ordinary rows, signed
batches, and the entire collection of labeled seeds. -/
def canonical :
    (((τ × Fin 2) ⊕ (ℕ ⊕ ((ℕ × Bool) ⊕ σ))) ⊕ Label) → ℕ → ℚ :=
  Sum.elim (Sum.elim
    (fun z => alternatingCompanion (![S z.1,T z.1] z.2+4) (J z.1))
    (Sum.elim (fun i => alternatingCompanion (e i) (j i))
      (Sum.elim (fun z => ordinaryCompanion (if z.2 then P z.1 else Q z.1) (z.1+1))
        (fun i => ordinaryCompanion (r i) (d i)))))
    (fun f => f.companion f.seedIndex)

def jointSpace : Submodule ℚ SequenceGerm :=
  germSpan (canonical P Q r d e j S T J)

variable (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i) (hc : Compatible P Q r d)
    (b : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i) (hinjJ : Function.Injective J)
    (hw : ∀ i,J i < (S i+4)/2)

include hP hPQ hr hinj hne hd hc hb hfirst he hgap hj hje hk hjk hst hJ hinjJ hw

theorem canonical_independent :
    AlgebraicIndependent K (fun i => series (canonical P Q r d e j S T J i)) := by
  convert Mixed.batches_with_pairs_and_all_seeds P Q hP hPQ r d hr hinj hne hd hc
    b e j hb hfirst he hgap hj hje k hk hjk S T J hst hJ hinjJ hw using 1
  funext i
  rcases i with (z | (i | (z | i))) | f <;> rfl

/-- Exact dependence criterion for arbitrary finite mixtures in the
infinite joint span, including changes to arbitrary finite prefixes. -/
theorem algebraicIndependent_iff {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    AlgebraicIndependent K (fun i => series (U i)) ↔
      LinearIndependent ℚ (fun i => (U i : SequenceGerm)) :=
  MixedCompanionGermFields.Infinite.series_independent_iff (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU

theorem coordinates {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    QuarticRepresentativeDerivativeFields.HasCoordinates (valueField U) (germRank U) :=
  MixedCompanionGermFields.Infinite.family_coordinates (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU

theorem trdeg {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    Algebra.trdeg K (valueField U) = germRank U :=
  MixedCompanionGermFields.Infinite.family_trdeg (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU

theorem rational {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    Nonempty (FractionRing (MvPolynomial (Fin (germRank U)) K) ≃ₐ[K] valueField U) :=
  MixedCompanionGermFields.Infinite.family_rational (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU

theorem membership_iff {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    series u ∈ valueField U ↔ (u : SequenceGerm) ∈ germSpan U :=
  MixedCompanionGermFields.Infinite.series_mem_valueField_iff (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU u hu

theorem field_inclusion_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    valueField U ≤ valueField V ↔ germSpan U ≤ germSpan V :=
  MixedCompanionGermFields.Infinite.valueField_le_iff (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U V hU hV

theorem field_equality_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    valueField U = valueField V ↔ germSpan U = germSpan V :=
  MixedCompanionGermFields.Infinite.valueField_eq_iff (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U V hU hV

theorem relative_degree {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (h : germSpan U ≤ germSpan V) :
    Algebra.trdeg (valueField U)
      (IntermediateField.extendScalars (valueField_le_of_germSpan_le U V h)) =
      ↑(germRank V-germRank U) :=
  MixedCompanionGermFields.Infinite.relative_trdeg (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U V hU hV h

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Germs


-- SOURCE: BinomialPowerSums/CompanionBlocksInfinite.lean

/-!
# Two full ordinary blocks and arbitrary individual companion indices

Both selected exponents contribute every positive companion. Each
other selected exponent may contribute any one positive companion, with
no restriction on the cardinality of the index type. The argument also
retains every finite independent family of odd harmonic invariants.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


def rational {ι : Type*} (p q : ℕ) (r j : ι → ℕ) :
    (ℕ × Bool) ⊕ ι → ℚ⟦X⟧ :=
  Sum.elim (fun z => pair p q z.1 z.2) (fun i => U (r i-1) (j i))

theorem over_odd {ι κ : Type*} [Finite κ]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i => rationalLift (rational p q r j i)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set ι := Sum.inr ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inr_injective.injOn
  let := ht.fintype
  let bound : (ℕ × Bool) ⊕ ι → ℕ := Sum.elim (fun z => z.1+1) j
  let N := hs.toFinset.sup bound
  have hN (x) (hx : x ∈ s) : bound x ≤ N :=
    Finset.le_sup (f:=bound) (hs.mem_toFinset.mpr hx)
  let e : s ⊕ κ → Index t κ N := Sum.elim (fun z => match z with
    | ⟨Sum.inl (n,b),hn⟩ => some (Sum.inr (⟨n,hN _ hn⟩,b))
    | ⟨Sum.inr i,hi⟩ => some (Sum.inl (Sum.inl ⟨i,hi⟩)))
    (fun a => some (Sum.inl (Sum.inr a)))
  have he : Function.Injective e := by
    let decode : Index t κ N → Option (((ℕ × Bool) ⊕ ι) ⊕ κ) :=
      Option.map (Sum.elim
        (Sum.elim (fun i => Sum.inl (Sum.inr i.val)) Sum.inr)
        (fun z => Sum.inl (Sum.inl (z.1.val,z.2))))
    let f : s ⊕ κ → ((ℕ × Bool) ⊕ ι) ⊕ κ := Sum.map Subtype.val id
    have hf : Function.Injective f :=
      Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩
    have hdecode (x : s ⊕ κ) : decode (e x)=some (f x) := by
      rcases x with ⟨⟨n,b⟩|i,hi⟩ | a <;> rfl
    intro x y h
    apply hf
    exact Option.some.inj ((hdecode x).symm.trans ((congrArg decode h).trans (hdecode y)))
  have h := stages p q hp hpq (fun i : t => r i.val) (fun i : t => j i.val)
    (fun i => hr i.val) (hinj.comp Subtype.val_injective)
    (fun i => hne i.val) (fun i => hj i.val) v hv hz hlin N
  apply SeedInvariantScalars.independent_of_joint v
  convert h.comp e he using 1
  funext z
  rcases z with ⟨⟨n,b⟩|i,hi⟩ | a
  · rfl
  · change rationalLift (U (r i-1) (j i)) =
      rationalLift (stage p q (fun i : t => r i.val) (fun i : t => j i.val) N ⟨i,hi⟩)
    rw [stage,if_pos (show j i ≤ N from hN _ hi)]
  · rfl

theorem joint_odd {ι κ : Type*} [Finite κ]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (rational p q r j i))
        (fun k => rationalLift (v k))) := by
  have hm : Set.range (fun i => rationalLift (v i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField v) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem v i⟩,rfl⟩
  exact (OddDigitLaw.independent_of_linearIndependent v hv hlin).sumElim_of_tower
    (S:=SeedInvariantScalars.extendedField v) hm
    (over_odd p q hp hpq r j hr hinj hne hj v hv hz hlin)

/-- Both reference rows at every positive index and one other row
per remaining exponent, as actual series. -/
def ordinaryFamily {ι : Type*} (p q : ℕ) (r j : ι → ℕ) : (ℕ × Bool) ⊕ ι → L :=
  Sum.elim (fun z => series (ordinaryCompanion (if z.2 then p else q) (z.1+1)))
    (fun i => series (ordinaryCompanion (r i) (j i)))

theorem ordinaryFamily_eq {ι : Type*} (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q)
    (r j : ι → ℕ) (hr : ∀ i,3 ≤ r i) :
    ordinaryFamily p q r j = fun i => rationalLift (rational p q r j i) := by
  funext z
  rcases z with ⟨n,b⟩ | i
  · cases b <;> simp [ordinaryFamily,rational,pair,U,lift_mk,
      Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.sub_add_cancel (by omega : 1 ≤ q)]
  · simp only [ordinaryFamily,rational,Sum.elim_inr,U,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)]

/-- All positive ordinary companions at two prescribed exponents and
one individually chosen companion at every other selected exponent. -/
theorem two_blocks {ι : Type*}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (field seeds) (ordinaryFamily p q r j) := by
  rw [ordinaryFamily_eq p q hp hpq r j hr]
  let v : Empty → ℚ⟦X⟧ := fun i => nomatch i
  exact (joint_odd p q hp hpq r j hr hinj hne hj v
    (fun i => nomatch i) (fun i => nomatch i) linearIndependent_empty_type).comp
    Sum.inl Sum.inl_injective

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := L) fun _ => rfl

/-- Joint independence with the values of every ordinary and signed
seed of exponent at least three over the original rational function field. -/
theorem two_blocks_and_all_seeds {ι : Type*}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (ordinaryFamily p q r j)
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _
    (two_blocks p q hp hpq r j hr hinj hne hj)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks


-- SOURCE: BinomialPowerSums/CompanionBlocksMixed.lean

/-!
# Two full ordinary blocks with independently prescribed signed rows

The odd harmonic differences survive every ordinary stage, including
the second Leibniz direction used for the pair correction. The signed
recovery can therefore proceed over both infinite blocks and all the
individually assigned ordinary companions.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Mixed

variable {σ : Type*}

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits SignedPrescribed
open PrescribedMixed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ
local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ ↦ rfl

private theorem independent_sum_left_replace {K A ι κ : Type*}
    [CommRing K] [CommRing A] [Algebra K A]
    {x y : ι → A} (v : κ → A) (hxy : ∀ i,x i=y i)
    (h : AlgebraicIndependent K (Sum.elim x v)) :
    AlgebraicIndependent K (Sum.elim y v) := by
  have he : x=y := funext hxy
  rw [← he]
  exact h

private theorem actual_signed_row (r k : ℕ) (hr : 1 ≤ r) :
    rationalLift (HalfBlocks.row (r-1) k)=series (alternatingCompanion r k) := by
  change (liftQ (mk (alternatingCompanion (r-1+1) k)) : L)=_
  rw [Nat.sub_add_cancel hr]
  exact lift_mk (alternatingCompanion r k)

private theorem supported (p q : ℕ) (r d : σ → ℕ) (i : (ℕ × Bool) ⊕ σ) :
    Supported HalfBlocks.m 0 (rationalLift (rational p q r d i)) := by
  rcases i with ⟨n,b⟩ | i
  · cases b <;> exact CrossConstants.ordinary_supported_half _ _
  · exact CrossConstants.ordinary_supported_half _ _

/-- Signed normalized quotients remain jointly independent with the
entire ordinary tower whenever their actual differences are independent. -/
theorem reduced_joint_from_differences {ι : Type*} [Finite ι]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (s : ℕ) (t : ι → ℕ)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (parameters s t i)))
        (ordinaryFamily p q r d)) := by
  rw [ordinaryFamily_eq p q hp hpq r d hr]
  let w := rational p q r d
  have h := joint_odd p q hp hpq r d hr hinj hne hd
    (differences s t) (differences_law s t) (differences_zero s t) hlin
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (differences s t i))
        (fun i ↦ rationalLift (w i))) := by
    convert h.comp (Equiv.sumComm ι ((ℕ × Bool) ⊕ σ))
      (Equiv.sumComm ι ((ℕ × Bool) ⊕ σ)).injective using 1
    funext z
    cases z <;> rfl
  have hdiff := SeedInvariantScalars.independent_of_joint w hswap
  have hred := relative_reduced_family w
    (supported p q r d) s t hdiff
  have hOrd : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (w i)) :=
    h.comp Sum.inl Sum.inl_injective
  have hm : Set.range (fun i ↦ rationalLift (w i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
  exact hOrd.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hred

/-- Relative variable-index signed recovery retains the entire ordinary
tower, including its repeated exponents. -/
theorem joint_from_differences {ι : Type*} [Finite ι]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (s : ℕ) (t : ι → ℕ) (j : Option ι → ℕ)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (parameters s t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (parameters s t i) (j i)))
        (ordinaryFamily p q r d)) := by
  have h := reduced_joint_from_differences p q hp hpq r d hr hinj hne hd s t hlin
  rw [ordinaryFamily_eq p q hp hpq r d hr] at h ⊢
  apply variable_companions_joint_invariants (parameters s t) j
    (by rintro (_|i); exact hs; exact ht i) hj hjs (rational p q r d) ?_
    h
  intro k hk i
  rcases i with ⟨n,b⟩ | i
  · cases b <;> exact CrossConstants.ordinary_weighted_half_constant _ _ k hk
  · exact CrossConstants.ordinary_weighted_half_constant _ _ k hk

/-- An actual finite signed quotient certificate suffices for variable
indices jointly with all repeated ordinary blocks. -/
theorem joint_of_reduced {n : ℕ}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (s j : Fin n → ℕ) (hs : ∀ i,2 ≤ s i)
    (hj : ∀ i,0 < j i) (hjs : ∀ i,j i < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
        (ordinaryFamily p q r d)) := by
  classical
  cases n with
  | zero =>
    have ho := two_blocks p q hp hpq r d hr hinj hne hd
    convert ho.comp (Equiv.emptySum (Fin 0) ((ℕ × Bool) ⊕ σ))
      (Equiv.emptySum (Fin 0) ((ℕ × Bool) ⊕ σ)).injective using 1
    funext z
    cases z with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  | succ n =>
    let jo : Option (Fin n) → ℕ := fun o ↦ o.elim (j 0) (fun i ↦ j i.succ)
    have h := joint_from_differences p q hp hpq r d hr hinj hne hd (s 0)
      (fun i : Fin n ↦ s i.succ) jo (hs 0) (fun i ↦ hs i.succ)
      (by rintro (_|i); exact hj 0; exact hj i.succ)
      (by rintro (_|i); exact hjs 0; exact hjs i.succ)
      (differences_of_reduced_independence s hlin)
    let e := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl ((ℕ × Bool) ⊕ σ))
    convert h.comp e e.injective using 1
    funext z
    cases z with
    | inl i => refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
    | inr i => rfl

/-- The actual-exponent form of variable-index recovery. The conversion
acts on the signed values before the independent families are joined. -/
theorem actual_joint_of_reduced {n : ℕ}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : ∀ i,3 ≤ e i)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)) := by
  have h := joint_of_reduced p q hp hpq r d hr hinj hne hd (fun i ↦ e i-1) j
    (fun i ↦ by have := he i; omega) hj
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := he i; omega : 1 ≤ e i)] using hje i)
    hlin
  apply independent_sum_left_replace (ordinaryFamily p q r d) ?_ h
  intro i
  exact actual_signed_row (e i) (j i) (by have := he i; omega)

/-- Up to six distinct signed exponents at independently prescribed
positive admissible indices coexist with the full two-block ordinary family.
The ordinary and signed exponent sets need not be disjoint. -/
theorem at_most_six {n : ℕ} (hn : n ≤ 6)
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hj i; have := hje i; omega
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hmin i
    have hk := hmin k
    change e i-1=e k-1 at hik
    omega
  exact actual_joint_of_reduced p q hp hpq r d hr hinj hne hd e j
    (fun i ↦ by have := hmin i; omega) hj hje
    (reduced_at_most_six hn (fun i ↦ e i-1) hei (fun i ↦ by have := hmin i; omega))

/-- One signed cutoff depends only on its finite cardinality. It is
uniform over the whole two-block ordinary family, both selected exponents, and every
individually chosen signed companion index. -/
theorem uniform (n : ℕ) :
    ∃ N : ℕ,∀ p q : ℕ,3 ≤ p → p < q →
      ∀ r d : σ → ℕ,(∀ i,3 ≤ r i) → Function.Injective r →
      (∀ i,r i ≠ p ∧ r i ≠ q) → (∀ i,0 < d i) →
      ∀ e j : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
        (∀ i,0 < j i) → (∀ i,j i < e i/2) →
          AlgebraicIndependent (field seeds)
            (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
              (ordinaryFamily p q r d)) := by
  obtain ⟨N,hN⟩ := uniform_differences n 3
  refine ⟨max (N+1) 4,?_⟩
  intro p q hp hpq r d hr hinj hne hd e j he hE hj hje
  have hmin (i : Fin n) : 4 ≤ e i := (le_max_right _ _).trans (hE i)
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hmin i
    have hk := hmin k
    change e i-1=e k-1 at hik
    omega
  have hlin := MixedVariable.reduced_linear_of_differences 3 (fun i ↦ e i-1)
    (hN (fun i ↦ e i-1) hei (fun i ↦ by have := hE i; omega))
  exact actual_joint_of_reduced p q hp hpq r d hr hinj hne hd e j
    (fun i ↦ by have := hmin i; omega) hj hje hlin

/-- Every seed value may be retained with the full exact mixed tower
over the original rational function field. -/
theorem at_most_six_with_seeds {n : ℕ} (hn : n ≤ 6)
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (at_most_six hn p q hp hpq r d hr hinj hne hd e j he hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Mixed


-- SOURCE: BinomialPowerSums/CompanionBlocksSignedTower.lean

/-!
# Signed pair towers over two complete ordinary blocks

An arbitrary admissible signed pair is allowed at each distinct
index above the signed base. In particular two chosen signed exponents
may recur throughout their common admissible range. Neither an ordinary
index cutoff nor disjointness of the two exponent sets is required.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Mixed

open PowerSeries PrimeJet SharedPrime CompanionJets HarmonicDigits
open Companions (alternatingCompanion)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "L" => LaurentSeries ℂ
local instance tailSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance tailSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ => rfl

variable {σ : Type*} {ι : Type}

theorem append_pairs {τ : Type*}
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (e j : τ → ℕ)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hbase : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)))
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d))) := by
  have hle : field seeds ≤ field (SignedPairs.base (k+1)) :=
    IntermediateField.adjoin.mono _ _ _ (fun _ h => .inl (.inl h))
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (HalfBlocks.towerRows S T J) :=
    SignedPairs.tower k hk S T J hst hJ hinjJ hw
  have hmem (i) : ordinaryFamily p q r d i ∈ SignedPairs.base (k+1) := by
    rw [ordinaryFamily_eq p q hp hpq r d hr]
    apply Or.inr
    rcases i with ⟨n,b⟩ | i
    · cases b
      · exact ⟨q-1,n+1,rfl⟩
      · exact ⟨p-1,n+1,rfl⟩
    · exact ⟨r i-1,d i,rfl⟩
  apply hbase.sumElim_of_tower (S:=E) _ htail
  rintro _ ⟨(i|i),rfl⟩
  · have hi : series (alternatingCompanion (e i) (j i)) ∈
        field (SignedPairs.base (k+1)) :=
      IntermediateField.subset_adjoin _ _
        (SignedPairs.signed_mem (by have := hj i; have := hje i; omega)
          (hje i) (by have := hjk i; omega))
    exact ⟨⟨_,hi⟩,rfl⟩
  · have hi : ordinaryFamily p q r d i ∈ field (SignedPairs.base (k+1)) :=
      IntermediateField.subset_adjoin _ _ (hmem i)
    exact ⟨⟨_,hi⟩,rfl⟩

/-- Up to six distinct signed base exponents with individual admissible
indices, followed by arbitrary admissible signed pairs. -/
theorem with_pairs {n : ℕ} (hn : n ≤ 6)
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d))) :=
  append_pairs p q hp hpq r d hr e j hj hje
    (at_most_six hn p q hp hpq r d hr hinj hne hd e j he hj hje)
    k hk hjk S T J hst hJ hinjJ hw

/-- For every finite signed base size there is a single signed cutoff
independent of the ordinary blocks, the individual indices and the
entire subsequent signed tower. -/
theorem uniform_with_pairs (n : ℕ) :
    ∃ N : ℕ, ∀ p q : ℕ,3 ≤ p → p < q →
      ∀ r d : σ → ℕ,(∀ i,3 ≤ r i) → Function.Injective r →
      (∀ i,r i ≠ p ∧ r i ≠ q) → (∀ i,0 < d i) →
      ∀ e j : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
        (∀ i,0 < j i) → (∀ i,j i < e i/2) →
        ∀ k : ℕ,0 < k → (∀ i,j i ≤ k) →
          ∀ S T J : ι → ℕ,(∀ i,S i < T i) → (∀ i,k < J i) →
            Function.Injective J → (∀ i,J i < (S i+4)/2) →
              AlgebraicIndependent (field seeds)
                (Sum.elim (HalfBlocks.towerRows S T J)
                  (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
                    (ordinaryFamily p q r d))) := by
  obtain ⟨N,hN⟩ := uniform (σ:=σ) n
  refine ⟨N,?_⟩
  intro p q hp hpq r d hr hinj hne hd e j he hE hj hje k hk hjk S T J hst hJ hinjJ hw
  exact append_pairs p q hp hpq r d hr e j hj hje
    (hN p q hp hpq r d hr hinj hne hd e j he hE hj hje)
    k hk hjk S T J hst hJ hinjJ hw

/-- The entire mixed tower jointly with all labelled seed values. -/
theorem with_pairs_and_all_seeds {n : ℕ} (hn : n ≤ 6)
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : Fin n → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (with_pairs hn p q hp hpq r d hr hinj hne hd e j he hj hje k hk hjk
      S T J hst hJ hinjJ hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Mixed


-- SOURCE: BinomialPowerSums/CompanionBlocksSignedInfinite.lean

/-!
# Infinitely many prescribed signed companions with two full ordinary blocks

Use finite character to retain the entire ordinary system as each finite
initial segment of the signed family is recovered. The result allows
infinitely many finite batches of arbitrary lengths, with no gap
restriction within a batch, and a separate positive admissible index
at each exponent. Above any common bound for these indices one may also
include an independent tower of signed pairs.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Mixed

open PowerSeries PrimeJet SharedPrime CompanionJets HarmonicDigits
open SignedHarmonicDigits SignedExtension
open Companions (alternatingCompanion)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "L" => LaurentSeries ℂ
local instance batchesSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance batchesSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ => rfl

variable {σ τ : Type*} {ι : Type}

/-- No finiteness restriction on either sign. -/
theorem arbitrary_of_reduced
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (e j : τ → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i => halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set τ := Sum.inl ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inl_injective.injOn
  let := ht.fintype
  let n := Fintype.card t
  let E : t ≃ Fin n := Fintype.equivFin _
  let a : Fin n → τ := Subtype.val ∘ E.symm
  have ha : Function.Injective a := Subtype.val_injective.comp E.symm.injective
  have h := actual_joint_of_reduced p q hp hpq r d hr hinj hne hd (e ∘ a) (j ∘ a)
    (fun i => by have := hj (a i); have := hje (a i); dsimp; omega)
    (fun i => hj (a i)) (fun i => hje (a i)) (hlin.comp a ha)
  let f : s → Fin n ⊕ ((ℕ × Bool) ⊕ σ) := fun z => match z with
    | ⟨Sum.inl i,hi⟩ => Sum.inl (E ⟨i,hi⟩)
    | ⟨Sum.inr i,_⟩ => Sum.inr i
  have hf : Function.Injective f := by
    have hdecode (x : s) : Sum.map a id (f x)=x.val := by
      rcases x with ⟨i|i,hi⟩
      · simp [a,f]
      · rfl
    intro x y hxy
    apply Subtype.ext
    rw [← hdecode x,← hdecode y,hxy]
  convert h.comp f hf using 1
  funext z
  rcases z with ⟨i|i,hi⟩
  · simp [a,f]
  · rfl

/-- Arbitrary consecutive batches after an initial block of up to six
terms. The separation thresholds depend only on the signed exponents
and the block lengths. -/
theorem batches
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily p q r d)) :=
  arbitrary_of_reduced p q hp hpq r d hr hinj hne hd e j hj hje
    (SignedExtension.independent b e hb hfirst he
      (fun i => by have := hj i; have := hje i; omega) hgap)

theorem batches_with_pairs
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d))) :=
  append_pairs p q hp hpq r d hr e j hj hje
    (batches p q hp hpq r d hr hinj hne hd b e j hb hfirst he hgap hj hje)
    k hk hjk S T J hst hJ hinjJ hw

/-- Joint independence over the original rational function field with
every signed and ordinary seed, plus the tower of later signed pairs. -/
theorem batches_with_pairs_and_all_seeds
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r d : σ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hd : ∀ i,0 < d i)
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily p q r d)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (batches_with_pairs p q hp hpq r d hr hinj hne hd b e j hb hfirst he hgap
      hj hje k hk hjk S T J hst hJ hinjJ hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.CompanionBlocks.Mixed
