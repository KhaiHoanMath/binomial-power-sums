import BinomialPowerSums.OrdinaryDigitBlocks

/-! # Rational realization of the low-digit Taylor series -/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Finset PowerSeries Companions

noncomputable section

/-- A power series and a sequence are obtained from one rational function regular at zero. -/
def RationalRealization (v : ℕ → ℚ) (f : PowerSeries ℚ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q.eval 0=1 ∧ f*(Q : PowerSeries ℚ)=(P : PowerSeries ℚ) ∧
    ∀ p : ℕ, v p*Q.eval (p:ℚ) = P.eval (p:ℚ)

namespace RationalRealization

theorem poly (P : Polynomial ℚ) : RationalRealization (fun p => P.eval (p:ℚ)) (P : PowerSeries ℚ) :=
  ⟨P,1,by simp,by simp,by simp⟩

theorem const (a : ℚ) : RationalRealization (fun _ => a) (C a) := by
  simpa using poly (Polynomial.C a)

theorem add {v w : ℕ → ℚ} {f g : PowerSeries ℚ} (hf : RationalRealization v f) (hg : RationalRealization w g) :
    RationalRealization (fun p => v p+w p) (f+g) := by
  obtain ⟨P,Q,hq,he,hp⟩ := hf
  obtain ⟨A,B,hb,ha,ht⟩ := hg
  refine ⟨P*B+A*Q,Q*B,by simp [hq,hb],?_,?_⟩
  · push_cast
    linear_combination (B:PowerSeries ℚ)*he+(Q:PowerSeries ℚ)*ha
  · intro p
    simp only [Polynomial.eval_mul,Polynomial.eval_add]
    linear_combination (B.eval (p:ℚ))*hp p+(Q.eval (p:ℚ))*ht p

theorem mul {v w : ℕ → ℚ} {f g : PowerSeries ℚ} (hf : RationalRealization v f) (hg : RationalRealization w g) :
    RationalRealization (fun p => v p*w p) (f*g) := by
  obtain ⟨P,Q,hq,he,hp⟩ := hf
  obtain ⟨A,B,hb,ha,ht⟩ := hg
  refine ⟨P*A,Q*B,by simp [hq,hb],?_,?_⟩
  · push_cast
    linear_combination g*(B:PowerSeries ℚ)*he+(P:PowerSeries ℚ)*ha
  · intro p
    simp only [Polynomial.eval_mul]
    linear_combination (w p)*(B.eval (p:ℚ))*hp p+(P.eval (p:ℚ))*ht p

theorem pow {v : ℕ → ℚ} {f : PowerSeries ℚ} (hf : RationalRealization v f) (r : ℕ) :
    RationalRealization (fun p => v p^r) (f^r) := by
  obtain ⟨P,Q,hq,he,hp⟩ := hf
  refine ⟨P^r,Q^r,by simp [hq],?_,?_⟩
  · simpa [mul_pow] using congrArg (·^r) he
  · intro p; simpa [mul_pow] using congrArg (·^r) (hp p)

theorem sum {ι : Type*} (S : Finset ι) {v : ι → ℕ → ℚ} {f : ι → PowerSeries ℚ}
    (h : ∀ i∈S, RationalRealization (v i) (f i)) :
    RationalRealization (fun p => ∑ i∈S, v i p) (∑ i∈S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simpa [hi] using (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {ι : Type*} (S : Finset ι) {v : ι → ℕ → ℚ} {f : ι → PowerSeries ℚ}
    (h : ∀ i∈S, RationalRealization (v i) (f i)) :
    RationalRealization (fun p => ∏ i∈S, v i p) (∏ i∈S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simpa [hi] using (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end RationalRealization

private theorem geometric_realization (a : ℚ) (ha : 0≤a) :
    RationalRealization (fun p : ℕ => (1+a*p)⁻¹) (geometric (-a)) := by
  refine ⟨1,1+Polynomial.C a*Polynomial.X,by simp,?_,?_⟩
  · simpa using geometric_mul_one_sub (-a)
  · intro p
    simp [show (1+a*(p:ℚ))≠0 by positivity]

/-- The rational digit factor realizes the full Taylor series on every good high column. -/
theorem digitSeries_realization (a j : ℕ) (hj : j≤a) (r b t : ℕ) :
    RationalRealization (fun p => digitValue a j r b t p) (digitSeries a j r b t) := by
  have hlin (q : ℚ) (b : ℕ) : RationalRealization (digitProduct q b)
      (∏ h ∈ range b, (1+C (q*reciprocalWeight h)*X)) := by
    apply RationalRealization.prod
    intro i _
    convert RationalRealization.poly (1+Polynomial.C (q*reciprocalWeight i)*Polynomial.X) using 1
    · funext p
      simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      ring
    · push_cast
      rfl
  have hgeo (q : ℚ) (hq : 0≤q) (b : ℕ) : RationalRealization (fun p => (digitProduct q b p)⁻¹)
      (side (fun h => -q*reciprocalWeight h) b) := by
    simpa [side,digitProduct,Finset.prod_inv_distrib,mul_comm,mul_assoc,mul_left_comm] using
      RationalRealization.prod (range b) (fun i _ => geometric_realization (q*reciprocalWeight i)
        (mul_nonneg hq (by dsimp [reciprocalWeight]; positivity)))
  exact (((hlin a b).mul (hgeo j (Nat.cast_nonneg _) t)).mul
    (hgeo ((a:ℚ)-j) (sub_nonneg.mpr (by exact_mod_cast hj)) (b-t))).pow r

/-- Rational sequence corresponding to a full low-digit residual. -/
def residualValue {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b a j p : ℕ) : ℚ :=
  ∑ i, (P i).eval ((b:ℚ)+(a:ℚ)*p) * ∑ t ∈ range (b+i.val+1),
    ((b+i.val).choose t : ℚ)^r*digitValue a j r (b+i.val) t p

/-- The formal residual and its integer-point evaluations share a rational realization. -/
theorem digitResidual_realization {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b a j : ℕ) (hj : j≤a) :
    RationalRealization (residualValue P r b a j) (digitResidual P r b a j) := by
  apply RationalRealization.sum
  intro i _
  apply RationalRealization.mul
  · convert RationalRealization.poly ((P i).comp (Polynomial.C (b:ℚ)+Polynomial.C (a:ℚ)*Polynomial.X)) using 1
    funext p
    simp
  · apply RationalRealization.sum
    intro t _
    exact (RationalRealization.const _).mul (digitSeries_realization a j hj r (b+i.val) t)

end

end BinomialPowerSums.OrdinaryDigitExpansion
