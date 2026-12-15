import BinomialPowerSums.SeedRamifiedParameters

/-! # Half-integral exponents require even ramification

For a solution on the signed double cover `z = −x²` the Euler operator
acts on the Laurent coefficient of exponent `m` by `m/2`. An odd
exponent cannot occur if a nilpotent frame exists on an odd cover.
The proof uses the explicitly descended residue polynomial, whose
roots have denominators dividing the ramification index.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Parity

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open SeedJordan
local notation "ρ" => (signedPull.comp baseMap)
variable {e n d b : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]
  {D : Connection QK V} {F : Frame he n d V}

/-- A Laurent-valued horizontal functional on the signed quadratic cover. -/
structure Signed (D : Connection QK V) (f : V →+ L) : Prop where
  scalar : ∀ a v, f (a • v) = ρ a * f v
  euler : ∀ v, (2 : L) * f (z • D.deriv v) = x * laurentD (f v)

variable {f : V →+ L}

theorem signed_parameter : ρ z = -(x^2) := by
  rw [RingHom.comp_apply,← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,
    Polynomial.coe_X]
  exact signedPull_x

theorem signed_regular {a : QK} (ha : Regular a) : Above (ρ a) 0 := by
  obtain ⟨p,hp⟩ := ha
  intro m hm
  rw [RingHom.comp_apply,hp]
  by_cases h : 2 ∣ m
  · obtain ⟨j,rfl⟩ := h
    rw [signedPull_coeff,powerSeries_above _ _ (by omega : j < 0),mul_zero]
  · exact signedPull_coeff_off _ _ h

theorem Signed.bounded (hf : Signed D f) (F : Frame he n d V) (k : ℤ) :
    ∃ m : ℤ, ∀ v ∈ F.step k, Above (f v) m := by
  obtain ⟨s,hs⟩ := F.step_subset k
  let w (i) := (z^s)⁻¹ • F.basis i
  obtain ⟨m,hm⟩ := (Set.finite_range fun i => (f (w i)).order).bddBelow
  refine ⟨m,fun v hv => ?_⟩
  obtain ⟨a,ha,rfl⟩ := hs hv
  intro l hl
  rw [map_sum,HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hf.scalar]
  exact ((signed_regular (ha i)).mul
    (Above.of_order (show m ≤ (f (w i)).order from hm ⟨i,rfl⟩))) l (by omega)

theorem Signed.shift_coeff (hf : Signed D f) (a : ℚ) (v : V) (m : ℤ) :
    2 * (f (shift D a v)).coeff m = ((m : ℂ) - 2*a) * (f v).coeff m := by
  have hh := congrArg (fun g : L => g.coeff m) (hf.euler v)
  change ((2 : L) * f (z • D.deriv v)).coeff m = (x * laurentD (f v)).coeff m at hh
  have ht : ((2 : L) * f (z • D.deriv v)).coeff m =
      (2 : ℂ) * (f (z • D.deriv v)).coeff m := by simpa only [Nat.cast_ofNat] using nat_mul_coeff 2 (f (z • D.deriv v)) m
  rw [ht,show (x * laurentD (f v)).coeff m = (m : ℂ) * (f v).coeff m from
    euler_coeff _ _] at hh
  rw [shift,map_sub,hf.scalar (a : QK),map_ratCast,HahnSeries.coeff_sub,rat_mul_coeff]
  linear_combination hh

theorem Signed.parameter_coeff (hf : Signed D f) (v : V) (k : ℕ) (m : ℤ) :
    (f (z^k • v)).coeff m = (-1 : ℂ)^k * (f v).coeff (m-2*k) := by
  rw [hf.scalar,map_pow,signed_parameter,show (-(x^2))^k = (-1 : L)^k*(x^2)^k by rw [← neg_one_mul (x^2),mul_pow],
    show x = HahnSeries.single 1 1 from PowerSeries.coe_X,
    ← pow_mul,HahnSeries.single_pow,one_pow,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat,
    mul_assoc]
  have h := constant_mul_coeff ((-1 : ℂ)^k) (HahnSeries.single (2*(k : ℤ)) 1 * f v) m
  rw [map_pow,map_neg,map_one,HahnSeries.coeff_single_mul,one_mul] at h
  exact h

private theorem Signed.recover (hf : Signed D f) {s : List ℚ} {v : V} {m : ℤ}
    (hs : ∀ a ∈ s, (m : ℚ) ≠ 2*a)
    (hz : (f (factors D s v)).coeff m = 0) : (f v).coeff m = 0 := by
  induction s with
  | nil => exact hz
  | cons a s ih =>
    apply ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    have h := hf.shift_coeff a (factors D s v) m
    rw [factors_cons] at hz
    rw [hz,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr
      (by exact_mod_cast (hs a (List.mem_cons_self ..))))

private theorem integral_multiple {k : ℕ} {a : ℚ} (he : 0 < e)
    (ha : a ∈ extra e b k) : ∃ j : ℤ, a * e = j := by
  induction k with
  | zero => simp [extra] at ha
  | succ k ih =>
    rw [extra_succ,List.mem_append] at ha
    rcases ha with ha|ha
    · exact ih ha
    · obtain rfl := (List.mem_replicate.mp ha).2
      exact ⟨-((k+1 : ℕ) : ℤ),by rw [div_mul_cancel₀ _ (by exact_mod_cast he.ne' : (e:ℚ) ≠ 0),
        Int.cast_neg,Int.cast_natCast]⟩

private theorem no_half_root (he : 0 < e) (ho : Odd e) {m : ℤ} (hm : Odd m)
    (a : ℚ) (ha : a ∈ List.replicate b 0 ++ extra e b (e-1)) : (m : ℚ) ≠ 2*a := by
  intro h
  have hi : ∃ j : ℤ, a*e = j := by
    rcases List.mem_append.mp ha with ha|ha
    · obtain rfl := (List.mem_replicate.mp ha).2
      exact ⟨0,by simp⟩
    · exact integral_multiple he ha
  obtain ⟨j,hj⟩ := hi
  have heq : (m : ℚ)*e = 2*j := by rw [h,mul_assoc,hj]
  have heq' : m * (e : ℤ) = 2*j := by exact_mod_cast heq
  have hodd := hm.mul (by exact_mod_cast ho : Odd (e : ℤ))
  rw [heq'] at hodd
  obtain ⟨a,ha⟩ := hodd
  omega

/-- A single odd coefficient of any Laurent-valued solution rules out a
nilpotent frame after every odd ramification. -/
theorem Signed.even_of_odd_coeff (hf : Signed D f) (h : HasFrameAt he D b)
    {v : V} {m : ℤ} (hm : Odd m) (hn : (f v).coeff m ≠ 0) : Even e := by
  by_contra hne
  have ho := Nat.not_even_iff_odd.mp hne
  obtain ⟨n,d,F,A,h,hnil⟩ := h
  let k := -((e-1 : ℕ) : ℤ)
  obtain ⟨l,hl⟩ := hf.bounded F k
  have step (q : ℕ) (i : ℤ) (hi : i < l+q) (hodd : Odd i) (w : V)
      (hw : w ∈ F.step k) : (f w).coeff i = 0 := by
    induction q generalizing i w with
    | zero => exact hl w hw _ (by omega)
    | succ q ih =>
      have hnew : factors D (List.replicate b 0 ++ extra e b (e-1)) w ∈
          F.step (k+(e : ℤ)) := by
        rw [show k+(e : ℤ) = 1 by unfold k; omega]
        simpa only [factors,List.foldr_append,Int.cast_zero,zero_div,zero_add] using
          h.raise hnil (h.raise_to_zero hnil (e-1) hw)
      obtain ⟨u,hu,heq⟩ := F.parameter_step k hnew
      apply hf.recover (no_half_root (b := b) he ho hodd)
      rw [heq]
      have hz := hf.parameter_coeff u 1 i
      rw [pow_one,Nat.cast_one,mul_one,ih (i-2) (by omega)
        (hodd.sub_even (by exact even_two)) u hu,mul_zero] at hz
      exact hz
  obtain ⟨s,hs⟩ := F.step_absorbs k v
  have hz := step ((m+2*s-l).toNat+1) (m+2*s) (by omega)
    (hm.add_even (even_two_mul _)) _ hs
  rw [hf.parameter_coeff,add_sub_cancel_right] at hz
  exact hn ((mul_eq_zero.mp hz).resolve_left (by simp))

end
end BinomialPowerSums.GeometricObstruction.Ramified.Parity
