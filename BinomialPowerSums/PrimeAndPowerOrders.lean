import BinomialPowerSums.CyclotomicOrders
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient

/-! # Alternating orders at prime and power-of-two exponents

Every odd spectral index is a unit modulo twice the exponent in these two
families. The first two rank-two spectra also admit explicit quadratic forms.
-/

namespace BinomialPowerSums

/-- Every positive odd index below a prime exponent is a unit modulo twice the exponent. -/
theorem alternatingIndices_coprime_of_prime {r : ℕ} (hr : r.Prime) (j : Fin (r/2)) :
    (2*r).Coprime (2*j.val+1) := by
  rw [Nat.coprime_mul_iff_left, Nat.coprime_two_left, hr.coprime_iff_not_dvd]
  refine ⟨⟨j.val,rfl⟩, fun hd ↦ ?_⟩
  have hle := Nat.le_of_dvd (by omega : 0 < 2*j.val+1) hd
  have hj := j.isLt
  omega

/-- All odd indices are units modulo twice a power of two. -/
theorem alternatingIndices_coprime_of_twoPow (a : ℕ) (j : Fin ((2^a)/2)) :
    (2*2^a).Coprime (2*j.val+1) := by
  have h : Nat.Coprime 2 (2*j.val+1) := Nat.coprime_two_left.mpr ⟨j.val,rfl⟩
  rw [Nat.mul_comm, ← pow_succ]
  exact (Nat.coprime_pow_left_iff (Nat.succ_pos _) ..).mpr h

/-- Alternating sums at prime exponents have minimal order `⌊r/2⌋` over `ℂ(n)`. -/
theorem alternating_prime_least_order {r : ℕ} (hr : r.Prime) :
    HasLeastRecurrenceOrder (fun n ↦ (alternating r n : ℂ)) (r/2) :=
  alternating_least_order_of_coprime hr.two_le (alternatingIndices_coprime_of_prime hr)

/-- Alternating sums at power-of-two exponents `2^(a+1)` have minimal order `2^a`. -/
theorem alternating_two_pow_least_order (a : ℕ) :
    HasLeastRecurrenceOrder (fun n ↦ (alternating (2^(a+1)) n : ℂ)) (2^a) := by
  have h : 2 ≤ 2^(a+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := a); omega
  simpa only [pow_succ (2:ℕ) a, Nat.mul_div_cancel _ (by decide : 0 < 2)] using
    alternating_least_order_of_coprime h (alternatingIndices_coprime_of_twoPow (a+1))

theorem alternating_four_least_order : HasLeastRecurrenceOrder (fun n ↦ (alternating 4 n : ℂ)) 2 :=
  alternating_two_pow_least_order 1

theorem alternating_five_least_order : HasLeastRecurrenceOrder (fun n ↦ (alternating 5 n : ℂ)) 2 :=
  alternating_prime_least_order (by decide : Nat.Prime 5)

/-- The last odd representative is coprime to `2r`: it is `r−1` or `r−2`. -/
theorem alternating_last_index_coprime {r : ℕ} (hr : 4 ≤ r) :
    (2*r).Coprime (2*(r/2-1)+1) := by
  apply Nat.coprime_mul_iff_left.mpr
  refine ⟨Nat.coprime_two_left.mpr ⟨r/2-1,rfl⟩, ?_⟩
  by_cases he : r%2 = 0
  · rw [show 2*(r/2-1)+1 = r-1 by omega, Nat.coprime_self_sub_right (by omega)]
    simp
  · rw [show 2*(r/2-1)+1 = r-2 by omega, Nat.coprime_self_sub_right (by omega)]
    exact Nat.coprime_two_right.mpr ⟨r/2, by omega⟩

private theorem alternating_value_cos (r k : ℕ) : Spectra.alternatingValue r k =
    (2 + 2 * Real.cos (2 * Spectra.angle r (2*k+1)))^r := by
  rw [Spectra.alternatingValue, pow_mul, Real.cos_two_mul]
  ring

private theorem fourth_power {x : ℝ} (h : x^2 = 2) : (2+x)^4 = 68+48*x := by
  linear_combination (x^2 + 8*x + 26) * h

private theorem fifth_power {x : ℝ} (h : x^2 = 5) : ((5+x)/2)^5 = 625/2+(275/2)*x := by
  linear_combination ((x^3 + 25*x^2 + 255*x + 1375)/32) * h

/-- The two alternating critical values for exponent four. -/
theorem alternating_four_values :
    Spectra.alternatingValue 4 0 = 68 + 48*Real.sqrt 2 ∧
    Spectra.alternatingValue 4 1 = 68 - 48*Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : (-Real.sqrt 2)^2 = 2 := by simpa only [neg_sq] using hs
  constructor
  · rw [alternating_value_cos, show 2 * Spectra.angle 4 (2*0+1) = Real.pi/4 by norm_num [Spectra.angle]; ring,
      Real.cos_pi_div_four]
    convert fourth_power hs using 1
    ring
  · rw [alternating_value_cos,
      show 2 * Spectra.angle 4 (2*1+1) = Real.pi-Real.pi/4 by norm_num [Spectra.angle]; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    convert fourth_power hn using 1 <;> ring

/-- The two alternating critical values for exponent five. -/
theorem alternating_five_values :
    Spectra.alternatingValue 5 0 = 625/2 + (275/2)*Real.sqrt 5 ∧
    Spectra.alternatingValue 5 1 = 625/2 - (275/2)*Real.sqrt 5 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : (-Real.sqrt 5)^2 = 5 := by simpa only [neg_sq] using hs
  have hcos : Real.cos (3*(Real.pi/5)) = (1-Real.sqrt 5)/4 := by
    rw [Real.cos_three_mul, Real.cos_pi_div_five]
    linear_combination ((Real.sqrt 5 + 3)/16) * hs
  constructor
  · rw [alternating_value_cos, show 2 * Spectra.angle 5 (2*0+1) = Real.pi/5 by norm_num [Spectra.angle]; ring,
      Real.cos_pi_div_five]
    convert fifth_power hs using 1
    ring
  · rw [alternating_value_cos,
      show 2 * Spectra.angle 5 (2*1+1) = 3*(Real.pi/5) by norm_num [Spectra.angle]; ring, hcos]
    convert fifth_power hn using 1 <;> ring

/-- The primitive odd spectral indices in the lower half of the residues modulo `2r`. -/
abbrev PrimitiveIndex (r : ℕ) := {j : Fin (r/2) // (2*r).Coprime (2*j.val+1)}

private abbrev Totative (r : ℕ) := {a : ℕ // a < 2*r ∧ (2*r).Coprime a}

private def reflectIndex {r : ℕ} (a : Totative r) : ℕ := if a.val < r then a.val else 2*r-a.val

private theorem reflectIndex_spec {r : ℕ} (hr : 2 ≤ r) (a : Totative r) :
    reflectIndex a < r ∧ (2*r).Coprime (reflectIndex a) ∧ Odd (reflectIndex a) := by
  obtain ⟨ha,hc⟩ := a.property
  have hn : a.val ≠ r := by
    intro he
    have hh := (Nat.coprime_mul_iff_left.mp hc).2
    simp [he] at hh
    omega
  have hp : (2*r).Coprime (reflectIndex a) := by
    unfold reflectIndex
    split_ifs <;> first | exact hc | exact (Nat.coprime_self_sub_right ha.le).mpr hc
  exact ⟨(by unfold reflectIndex; split_ifs <;> omega), hp,
    Nat.coprime_two_left.mp (Nat.coprime_mul_iff_left.mp hp).1⟩

private def totativeToPair {r : ℕ} (hr : 2 ≤ r) (a : Totative r) : Bool × PrimitiveIndex r :=
  ⟨decide (a.val < r), ⟨⟨reflectIndex a/2, by
    obtain ⟨hb,_,k,hk⟩ := reflectIndex_spec hr a
    omega⟩, by
    obtain ⟨_,hc,k,hk⟩ := reflectIndex_spec hr a
    rwa [show 2*(reflectIndex a/2)+1 = reflectIndex a by omega]⟩⟩

/-- Pairing a residue with its negative gives the real cyclotomic orbit count. -/
theorem totient_le_twice_primitive_card {r : ℕ} (hr : 2 ≤ r) :
    (2*r).totient ≤ 2*Fintype.card (PrimitiveIndex r) := by
  have hinj : Function.Injective (totativeToPair hr) := by
    intro a b hab
    have he := congrArg (fun x : Bool × PrimitiveIndex r ↦ x.2.val.val) hab
    change reflectIndex a/2 = reflectIndex b/2 at he
    obtain ⟨k,hk⟩ := (reflectIndex_spec hr a).2.2
    obtain ⟨l,hl⟩ := (reflectIndex_spec hr b).2.2
    have hh : reflectIndex a = reflectIndex b := by omega
    have hflag := congrArg Prod.fst hab
    change decide (a.val < r) = decide (b.val < r) at hflag
    apply Subtype.ext
    unfold reflectIndex at hh
    have ha := a.property.1
    have hb := b.property.1
    split_ifs at hh with x y y <;> simp_all <;> omega
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.totient_eq_card_lt_and_coprime]
  change Nat.card (Totative r) ≤ _
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool] using h

/-- The cyclotomic orbit gives the lower bound `φ(2r)/2` at every exponent. -/
theorem alternating_totient_order_bound {r m : ℕ} (hr : 2 ≤ r)
    (h : HasPolynomialRecurrence (fun n ↦ (alternating r n : ℂ)) m) : (2*r).totient/2 ≤ m := by
  have hc := alternating_coprime_order_bound hr h
  have ht := totient_le_twice_primitive_card hr
  change Fintype.card (PrimitiveIndex r) ≤ m at hc
  omega

/-- For every exponent at least four, the alternating sequence has no
first-order recurrence with rational-function coefficients over the complex numbers. -/
theorem alternating_order_at_least_two {r m : ℕ} (hr : 4 ≤ r)
    (h : HasPolynomialRecurrence (fun n ↦ (alternating r n : ℂ)) m) : 2 ≤ m := by
  let i : PrimitiveIndex r := ⟨⟨0, by omega⟩, by simp⟩
  let j : PrimitiveIndex r := ⟨⟨r/2-1, by omega⟩, alternating_last_index_coprime hr⟩
  have hij : i ≠ j := by
    intro hij
    have he := congrArg (fun k : PrimitiveIndex r ↦ k.val.val) hij
    change 0 = r/2-1 at he
    omega
  have ht : 1 < Fintype.card (PrimitiveIndex r) := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i,j,hij⟩⟩
  exact ht.trans_le (alternating_coprime_order_bound (by omega) h)

end BinomialPowerSums
