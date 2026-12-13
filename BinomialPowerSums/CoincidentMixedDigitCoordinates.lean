import BinomialPowerSums.CoincidentCoordinateIndependence

/-!
# Interleaving ordinary and odd prime digits

The coordinates are ordered as odd coefficient 0, ordinary coefficient 1,
odd coefficient 1, ordinary coefficient 2, and so on. Their jump locations
have divergent gaps. All arithmetic assertions below concern the actual
sum of the two rational series.
-/

namespace BinomialPowerSums.Coincident.MixedDigits

open PowerSeries Filter PrimeJet SharedPrime HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

abbrev Pair := digitSpace × OddDigitLaw.space

def toSeries : Pair →ₗ[ℚ] ℚ⟦X⟧ where
  toFun v := v.1.val+v.2.val
  map_add' _ _ := by change (_+_)+(_+_) = (_+_)+(_+_); abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_add,RingHom.id_apply]

@[simp] theorem coefficient (v : Pair) (n : ℕ) :
    coeff n (toSeries v) = coeff n v.1.val+coeff n v.2.val := map_add _ _ _

def liftLinear : ℚ⟦X⟧ →ₗ[ℚ] LaurentSeries ℂ where
  toFun := rationalLift
  map_add' := map_add rationalLift
  map_smul' q f := by
    rw [PowerSeries.smul_eq_C_mul,map_mul,rationalLift_C]
    change (q : LaurentSeries ℂ)*rationalLift f = q • rationalLift f
    exact (Rat.smul_def q (rationalLift f)).symm

def value : Pair →ₗ[ℚ] LaurentSeries ℂ := liftLinear.comp toSeries

@[simp] theorem value_apply (v : Pair) : value v = (liftQ (toSeries v) : LaurentSeries ℂ) := rfl

def coordinate (t : ℕ) : Pair →ₗ[ℚ] ℚ :=
  if t%2=0 then (coeff (t/2)).comp
    (OddDigitLaw.space.subtype.comp (LinearMap.snd ℚ digitSpace OddDigitLaw.space))
  else (coeff (t/2+1)).comp
    (digitSpace.subtype.comp (LinearMap.fst ℚ digitSpace OddDigitLaw.space))

@[simp] theorem coordinate_even (a : ℕ) (v : Pair) :
    coordinate (2*a) v = coeff a v.2.val := by simp [coordinate]

@[simp] theorem coordinate_odd (a : ℕ) (v : Pair) :
    coordinate (2*a+1) v = coeff (a+1) v.1.val := by
  have hm : (2*a+1)%2 = 1 := by omega
  have hd : (2*a+1)/2 = a := by omega
  simp [coordinate,hm,hd]

theorem separating (v : Pair) (hv : ∀ t, coordinate t v = 0) : v = 0 := by
  apply Prod.ext
  · apply Subtype.ext
    ext n
    cases n with
    | zero => simpa using v.1.property.constant_zero
    | succ n => simpa using hv (2*n+1)
  · apply Subtype.ext
    ext n
    simpa using hv (2*n)

def index (t p : ℕ) : ℕ :=
  if t%2=0 then OddDigitLaw.index (t/2) p else (t/2+1)*p

@[simp] theorem index_even (a p : ℕ) : index (2*a) p = OddDigitLaw.index a p := by
  simp [index]

@[simp] theorem index_odd (a p : ℕ) : index (2*a+1) p = (a+1)*p := by
  have hm : (2*a+1)%2 = 1 := by omega
  have hd : (2*a+1)/2 = a := by omega
  simp [index,hm,hd]

theorem index_tendsto (t : ℕ) : Tendsto (index t) atTop atTop := by
  change Tendsto (fun p => index t p) atTop atTop
  by_cases ht : t%2=0
  · simpa only [index,if_pos ht] using OddDigitLaw.index_tendsto (t/2)
  · simp only [index,if_neg ht]
    apply tendsto_atTop_mono _ tendsto_id
    intro p
    simpa using
      Nat.mul_le_mul_right p (Nat.succ_le_succ (Nat.zero_le (t/2)))

theorem index_gap (t d : ℕ) :
    ∀ᶠ p : ℕ in atTop, index t p+d < index (t+1) p := by
  filter_upwards [eventually_gt_atTop (2*d+3)] with p hp
  by_cases ht : t%2=0
  · have hn : (t+1)%2 ≠ 0 := by omega
    have hd : (t+1)/2 = t/2 := by omega
    rw [index,if_pos ht,index,if_neg hn,hd]
    dsimp [OddDigitLaw.index]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · have hn : (t+1)%2=0 := by omega
    have hd : (t+1)/2 = t/2+1 := by omega
    rw [index,if_neg ht,index,if_pos hn,hd]
    dsimp [OddDigitLaw.index]
    omega

theorem index_le_ordinary (t p : ℕ) : index t p ≤ (t/2+1)*p := by
  unfold index
  split_ifs
  · dsimp [OddDigitLaw.index]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · rfl

theorem index_le_odd (t p : ℕ) : index t p ≤ OddDigitLaw.index ((t+1)/2) p := by
  by_cases ht : t%2=0
  · have hd : (t+1)/2 = t/2 := by omega
    rw [index,if_pos ht,hd]
  · have hd : (t+1)/2 = t/2+1 := by omega
    rw [index,if_neg ht,hd]
    exact Nat.le_add_right _ _

theorem ordinary_zero (v : Pair) (t : ℕ)
    (hz : ∀ b < t, coordinate b v = 0) :
    ∀ n < t/2+1, coeff n v.1.val = 0 := by
  intro n hn
  cases n with
  | zero => exact v.1.property.constant_zero
  | succ n => simpa using hz (2*n+1) (by omega)

theorem odd_zero (v : Pair) (t : ℕ)
    (hz : ∀ b < t, coordinate b v = 0) :
    ∀ n < (t+1)/2, coeff n v.2.val = 0 := by
  intro n hn
  simpa using hz (2*n) (by omega)

theorem before (v : Pair) (t : ℕ) (hz : ∀ b < t, coordinate b v = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n < index t p,
      denExponent p (coeff n (toSeries v)) = 0 := by
  filter_upwards [v.1.property.before (t/2+1) (ordinary_zero v t hz),
    v.2.property.before ((t+1)/2) (odd_zero v t hz)] with p hf hg hp n hn
  have h₁ := hf hp n (hn.trans_le (index_le_ordinary t p))
  have h₂ := hg hp n (hn.trans_le (index_le_odd t p))
  rw [coefficient]
  exact Nat.eq_zero_of_le_zero ((den_add p _ _).trans (by rw [h₁,h₂]; rfl))

theorem supported (v : Pair) (t : ℕ) (hz : ∀ b < t+1, coordinate b v = 0) :
    Supported (index t) 0 (value v) := by
  refine ⟨toSeries v,?_,rfl⟩
  intro d
  filter_upwards [before v (t+1) hz,index_gap t d] with p hb hg hp _ n hn
  rw [hb hp n (by omega)]
  exact Nat.zero_le _

theorem jump_even (v : Pair) (a : ℕ)
    (hz : ∀ b < 2*a, coordinate b v = 0) (hc : coordinate (2*a) v ≠ 0) :
    Jump (index (2*a)) 0 (toSeries v) := by
  have h₁ : ∀ n < a+1, coeff n v.1.val = 0 := by
    simpa using ordinary_zero v (2*a) hz
  have h₂ : ∀ n < a, coeff n v.2.val = 0 := by
    simpa only [show (2*a+1)/2 = a by omega] using odd_zero v (2*a) hz
  have hc' : coeff a v.2.val ≠ 0 := by simpa using hc
  filter_upwards [before v (2*a) hz,v.1.property.before (a+1) h₁,
    v.2.property.jump a h₂ hc',eventually_gt_atTop 3] with p hb hf hg hp hprime
  refine ⟨hb hprime,?_⟩
  rw [index_even,coefficient]
  have hi : OddDigitLaw.index a p < (a+1)*p := by
    dsimp [OddDigitLaw.index]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have he := hf hprime _ hi
  rw [denExponent_add_eq p (by rw [he]; exact (hg hprime).2)]
  exact (hg hprime).2

theorem jump_odd (v : Pair) (a : ℕ)
    (hz : ∀ b < 2*a+1, coordinate b v = 0) (hc : coordinate (2*a+1) v ≠ 0) :
    Jump (index (2*a+1)) 0 (toSeries v) := by
  have h₁ : ∀ n < a+1, coeff n v.1.val = 0 := by
    simpa only [show (2*a+1)/2 = a by omega] using ordinary_zero v (2*a+1) hz
  have h₂ : ∀ n < a+1, coeff n v.2.val = 0 := by
    simpa only [show (2*a+1+1)/2 = a+1 by omega] using odd_zero v (2*a+1) hz
  have hc' : coeff (a+1) v.1.val ≠ 0 := by simpa using hc
  filter_upwards [before v (2*a+1) hz,v.1.property.jump (a+1) (by omega) h₁ hc',
    v.2.property.before (a+1) h₂,eventually_gt_atTop 3] with p hb hf hg hp hprime
  refine ⟨hb hprime,?_⟩
  rw [index_odd,coefficient,add_comm (coeff ((a+1)*p) v.1.val)]
  have hi : (a+1)*p < OddDigitLaw.index (a+1) p := by
    dsimp [OddDigitLaw.index]
    omega
  have he := hg hprime _ hi
  rw [denExponent_add_eq p (by rw [he]; exact (hf hprime).2)]
  exact (hf hprime).2

theorem jump (v : Pair) (t : ℕ)
    (hz : ∀ b < t, coordinate b v = 0) (hc : coordinate t v ≠ 0) :
    Jump (index t) 0 (toSeries v) := by
  rcases Nat.even_or_odd t with ⟨a,ha⟩ | ⟨a,ha⟩
  · have ht : t = 2*a := by omega
    rw [ht] at hz hc ⊢
    exact jump_even v a hz hc
  · have ht : t = 2*a+1 := by omega
    rw [ht] at hz hc ⊢
    exact jump_odd v a hz hc

end
end BinomialPowerSums.Coincident.MixedDigits
