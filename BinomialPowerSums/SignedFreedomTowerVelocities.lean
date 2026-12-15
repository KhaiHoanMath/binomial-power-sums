import BinomialPowerSums.SignedFreedomTowerDigits
import BinomialPowerSums.SignedFreedomRank
import BinomialPowerSums.CoincidentMixedDigitIndependence
import BinomialPowerSums.CoincidentSignedHalfDigits

/-!
# Interleaving the logarithmic and odd harmonic velocities

The shorter even window still contains each fixed finite collection
of the interleaved jumps used by `Coincident.MixedDigits`. Keep its
index function and apply the coordinate criterion to the enlarged
space of full-prime digit laws.
-/

namespace BinomialPowerSums.SignedFreedom

open PowerSeries Filter PrimeJet SharedPrime Coincident HarmonicDigits
open MixedDigits (index index_even index_odd index_tendsto index_gap index_le_ordinary
  index_le_odd liftLinear)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

namespace ShortDigits

abbrev Pair := shortSpace × OddDigitLaw.space

def toSeries : Pair →ₗ[ℚ] ℚ⟦X⟧ where
  toFun v := v.1.val+v.2.val
  map_add' _ _ := by change (_+_)+(_+_) = (_+_)+(_+_); abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_add,RingHom.id_apply]

@[simp] theorem coefficient (v : Pair) (n : ℕ) :
    coeff n (toSeries v) = coeff n v.1.val+coeff n v.2.val := map_add _ _ _

def value : Pair →ₗ[ℚ] LaurentSeries ℂ := liftLinear.comp toSeries

@[simp] theorem value_apply (v : Pair) : value v = (liftQ (toSeries v) : LaurentSeries ℂ) := rfl

def coordinate (t : ℕ) : Pair →ₗ[ℚ] ℚ :=
  if t%2=0 then (coeff (t/2)).comp
    (OddDigitLaw.space.subtype.comp (LinearMap.snd ℚ shortSpace OddDigitLaw.space))
  else (coeff (t/2+1)).comp
    (shortSpace.subtype.comp (LinearMap.fst ℚ shortSpace OddDigitLaw.space))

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
theorem paired_independent {ι : Type*} (f : ι → Pair) (hf : LinearIndependent ℚ f) :
    AlgebraicIndependent (field seeds) (fun i => value (f i)) := by
  apply CoordinateCriterion.independent_of_linearIndependent value coordinate separating
    index index_tendsto _ supported f hf
  intro v t hz hc
  exact ⟨toSeries v,jump v t hz hc,rfl⟩

/-- Two arbitrary rationally independent families obeying the ordinary
and odd prime-digit laws are jointly algebraically independent over the
field generated by every derivative of every seed in both families. -/
theorem independent_of_linearIndependent {ι κ : Type*}
    (f : ι → ℚ⟦X⟧) (g : κ → ℚ⟦X⟧)
    (hf : ∀ i, Law (f i)) (hg : ∀ j, OddDigitLaw.EventualLaw (g j))
    (hfl : LinearIndependent ℚ f) (hgl : LinearIndependent ℚ g) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => (liftQ (f i) : LaurentSeries ℂ))
        (fun j => (liftQ (g j) : LaurentSeries ℂ))) := by
  let f' : ι → shortSpace := fun i => ⟨f i,hf i⟩
  let g' : κ → OddDigitLaw.space := fun j => ⟨g j,hg j⟩
  have hfl' : LinearIndependent ℚ f' := by
    apply LinearIndependent.of_comp shortSpace.subtype
    exact hfl
  have hgl' : LinearIndependent ℚ g' := by
    apply LinearIndependent.of_comp OddDigitLaw.space.subtype
    exact hgl
  let v : ι ⊕ κ → Pair := Sum.elim
    (LinearMap.inl ℚ shortSpace OddDigitLaw.space ∘ f')
    (LinearMap.inr ℚ shortSpace OddDigitLaw.space ∘ g')
  have hv : LinearIndependent ℚ v := linearIndependent_inl_union_inr' hfl' hgl'
  have ha := paired_independent v hv
  convert ha using 1
  funext i
  cases i <;> simp [v,f',g',value_apply,toSeries]


end ShortDigits

/-- All signed harmonic quotients coexist with any independent family
satisfying the short full-prime digit law. Both families can be infinite. -/
theorem joint_velocities {ι κ : Type*} (e : ι → ℕ) (he : ∀ i,3 ≤ e i)
    (hi : Function.Injective e) (f : κ → ℚ⟦X⟧) (hf : LinearIndependent ℚ f)
    (hp : ∀ i,Law (f i)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (SignedHarmonicDigits.halfReduced (e i)))
        (fun i => rationalLift (f i))) := by
  have h := ShortDigits.independent_of_linearIndependent f
    (fun i => SignedHarmonicDigits.halfReduced (e i)) hp
    (fun i => SignedHarmonicDigits.half_reduced_law _)
    hf (reduced_independent e he hi)
  let a := Equiv.sumComm ι κ
  convert h.comp a a.injective using 1
  funext z
  cases z <;> rfl

end
end BinomialPowerSums.SignedFreedom
