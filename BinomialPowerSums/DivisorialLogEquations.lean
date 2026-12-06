import BinomialPowerSums.LogBoundaryEquations
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Divisorial logarithmic forms on a prime boundary chart

For prime non-zero-divisors, any divisor of their product is a unit times
a subproduct. Inverting the product of a finite family of prime equations
therefore makes exactly those elements into units which, up to a chart
unit, are monomials in those equations. Consequently all regular functions
invertible on the complement generate the same logarithmic forms, with
the same pole weights, as the finite family itself.
-/

namespace BinomialPowerSums.LogBoundary
open KaehlerDifferential
noncomputable section
variable {A S I : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Any divisor of a product of listed primes is a chart unit times a
product of listed primes. Only the listed primes must be non-zero-divisors. -/
theorem factor_divisor_of_prime_list_of_regular_prime_or_unit (t : I → A) (ht : ∀ i, Prime (t i) ∨ IsUnit (t i)) (hreg : ∀ i, IsLeftRegular (t i))
    (l : List I) {a b : A} (h : a*b = (l.map t).prod) :
    ∃ (v : Aˣ) (m : List I), a = (v : A)*(m.map t).prod := by
  induction l generalizing a b with
  | nil =>
    have ha : IsUnit a := isUnit_of_dvd_one ⟨b, by simpa using h.symm⟩
    exact ⟨ha.unit, [], by simp⟩
  | cons i l ih =>
    have hab : a*b = t i*(l.map t).prod := h
    have hd : t i ∣ a*b := ⟨_,hab⟩
    have hs : t i ∣ a ∨ t i ∣ b := (ht i).elim (fun hp ↦ hp.dvd_or_dvd hd) (fun hu ↦ Or.inr hu.dvd)
    rcases hs with ⟨a',ha⟩ | ⟨b',hb⟩
    · rw [ha, mul_assoc] at hab
      obtain ⟨u,m,hm⟩ := ih (hreg i hab)
      exact ⟨u,i::m,by rw [ha,hm]; simp only [List.map_cons,List.prod_cons]; ac_rfl⟩
    · rw [hb, mul_left_comm a] at hab
      exact ih (hreg i hab)

theorem factor_divisor_of_prime_list_of_regular (t : I → A) (ht : ∀ i, Prime (t i)) (hreg : ∀ i, IsLeftRegular (t i))
    (l : List I) {a b : A} (h : a*b = (l.map t).prod) :
    ∃ (v : Aˣ) (m : List I), a = (v : A)*(m.map t).prod :=
  factor_divisor_of_prime_list_of_regular_prime_or_unit t (fun i ↦ Or.inl (ht i)) hreg l h

theorem factor_divisor_of_prime_list [IsDomain A] (t : I → A) (ht : ∀ i, Prime (t i))
    (l : List I) {a b : A} (h : a*b = (l.map t).prod) :
    ∃ (v : Aˣ) (m : List I), a = (v : A)*(m.map t).prod :=
  factor_divisor_of_prime_list_of_regular t ht (fun i ↦ (IsRegular.of_ne_zero (ht i).ne_zero).left) l h

/-- Localizing at a product of primes only creates monomial units. -/
theorem factor_of_isUnit_localization_of_regular_prime_or_unit [Fintype I] (t : I → A) (ht : ∀ i, Prime (t i) ∨ IsUnit (t i)) (hreg : ∀ i, IsLeftRegular (t i))
    [IsLocalization.Away (∏ i, t i) S] (a : A) (ha : IsUnit (algebraMap A S a)) :
    ∃ (u : Aˣ) (m : List I), a = (u:A)*(m.map t).prod := by
  classical
  obtain ⟨n,b,hb⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (∏ i, t i)).mp ha
  have existsList (k : ℕ) : ∃ l : List I, (l.map t).prod = (∏ i, t i)^k := by
    induction k with
    | zero => exact ⟨[],by simp⟩
    | succ k ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨l ++ Finset.univ.toList, by rw [List.map_append, List.prod_append, hl, Finset.prod_map_toList, pow_succ]⟩
  obtain ⟨l,hl⟩ := existsList n
  exact factor_divisor_of_prime_list_of_regular_prime_or_unit t ht hreg l (hb.symm.trans hl.symm)

theorem factor_of_isUnit_localization_of_regular [Fintype I] (t : I → A) (ht : ∀ i, Prime (t i)) (hreg : ∀ i, IsLeftRegular (t i))
    [IsLocalization.Away (∏ i, t i) S] (a : A) (ha : IsUnit (algebraMap A S a)) :
    ∃ (u : Aˣ) (m : List I), a = (u:A)*(m.map t).prod :=
  factor_of_isUnit_localization_of_regular_prime_or_unit (S := S) t (fun i ↦ Or.inl (ht i)) hreg a ha

theorem factor_of_isUnit_localization [IsDomain A] [Fintype I] (t : I → A) (ht : ∀ i, Prime (t i))
    [IsLocalization.Away (∏ i, t i) S] (a : A) (ha : IsUnit (algebraMap A S a)) :
    ∃ (u : Aˣ) (m : List I), a = (u:A)*(m.map t).prod :=
  factor_of_isUnit_localization_of_regular (S := S) t ht (fun i ↦ (IsRegular.of_ne_zero (ht i).ne_zero).left) a ha

/-- The intrinsic index consists of all regular functions invertible on the complement. -/
abbrev DivisorialFunction (A S : Type*) [CommRing A] [CommRing S] [Algebra A S] :=
  {a : A // IsUnit (algebraMap A S a)}

def divisorialUnit (a : DivisorialFunction A S) : Sˣ := a.property.unit

variable [Fintype I] (t : I → A) [IsLocalization.Away (∏ i, t i) S]

theorem equation_isUnit (i : I) : IsUnit (algebraMap A S (t i)) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap A S) (Finset.dvd_prod_of_mem t (Finset.mem_univ i)))
    (IsLocalization.Away.algebraMap_isUnit (∏ i, t i))

def equationUnit (i : I) : Sˣ := (equation_isUnit (S := S) t i).unit

variable {K : Type*} [CommRing K] [Algebra K A] [Algebra K S] [IsScalarTower K A S]

private theorem indexed_dlog_mem {J : Type*} (v : J → Sˣ) (j : J) :
    dlog (K := K) (v j) ∈ logOne (A := A) v :=
  (show Submodule.span A (Set.range fun i ↦ dlog (K := K) (v i)) ≤ logOne (A := A) v
    from le_sup_right) (Submodule.subset_span ⟨j,rfl⟩)

/-- Every intrinsic divisorial logarithmic derivative belongs to the module
generated by logarithmic differentials of the prime equations. -/
theorem divisorial_dlog_mem_of_regular_prime_or_unit (ht : ∀ i, Prime (t i) ∨ IsUnit (t i)) (hreg : ∀ i, IsLeftRegular (t i)) (a : DivisorialFunction A S) :
    dlog (K := K) (divisorialUnit a) ∈ logOne (A := A) (equationUnit t) := by
  obtain ⟨u,l,hl⟩ := factor_of_isUnit_localization_of_regular_prime_or_unit (S := S) t ht hreg a.val a.property
  let v := equationUnit (S := S) t
  have hv (i : I) : (v i : S) = algebraMap A S (t i) := (equation_isUnit t i).unit_spec
  have hm (m : List I) : ((m.map v).prod : S) = algebraMap A S (m.map t).prod := by
    induction m with
    | nil => simp
    | cons i m ih => simp [hv,ih]
  have hu : divisorialUnit a = Units.map (algebraMap A S).toMonoidHom u * (l.map v).prod := by
    apply Units.ext
    change (a.property.unit : S) = (Units.map (algebraMap A S).toMonoidHom u : S) * _
    rw [a.property.unit_spec,hl,map_mul,Units.coe_map,hm]
    rfl
  have hm' (m : List I) : dlog (K := K) (m.map v).prod ∈ logOne (A := A) v := by
    induction m with
    | nil => simp [dlog]
    | cons i m ih =>
      rw [List.map_cons,List.prod_cons,dlog_mul]
      exact (logOne (A := A) v).add_mem (indexed_dlog_mem v i) ih
  rw [hu,dlog_mul]
  exact (logOne (A := A) v).add_mem ((show regularOne (K := K) (A := A) ≤ logOne v from le_sup_left) (dlog_chartUnit_mem u)) (hm' l)

theorem divisorial_dlog_mem_of_regular (ht : ∀ i, Prime (t i)) (hreg : ∀ i, IsLeftRegular (t i)) (a : DivisorialFunction A S) :
    dlog (K := K) (divisorialUnit a) ∈ logOne (A := A) (equationUnit t) :=
  divisorial_dlog_mem_of_regular_prime_or_unit t (fun i ↦ Or.inl (ht i)) hreg a

theorem divisorial_dlog_mem [IsDomain A] (ht : ∀ i, Prime (t i)) (a : DivisorialFunction A S) :
    dlog (K := K) (divisorialUnit a) ∈ logOne (A := A) (equationUnit t) :=
  divisorial_dlog_mem_of_regular t ht (fun i ↦ (IsRegular.of_ne_zero (ht i).ne_zero).left) a

theorem divisorialLogOne_eq_primeEquations_of_regular_prime_or_unit (ht : ∀ i, Prime (t i) ∨ IsUnit (t i)) (hreg : ∀ i, IsLeftRegular (t i)) :
    logOne (K := K) (A := A) (divisorialUnit (A := A) (S := S)) =
      logOne (equationUnit (S := S) t) := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact divisorial_dlog_mem_of_regular_prime_or_unit t ht hreg a
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact indexed_dlog_mem (divisorialUnit (A := A) (S := S)) ⟨t i,equation_isUnit t i⟩

theorem divisorialLogOne_eq_primeEquations_of_regular (ht : ∀ i, Prime (t i)) (hreg : ∀ i, IsLeftRegular (t i)) :
    logOne (K := K) (A := A) (divisorialUnit (A := A) (S := S)) =
      logOne (equationUnit (S := S) t) :=
  divisorialLogOne_eq_primeEquations_of_regular_prime_or_unit t (fun i ↦ Or.inl (ht i)) hreg

theorem divisorialLogOne_eq_primeEquations [IsDomain A] (ht : ∀ i, Prime (t i)) :
    logOne (K := K) (A := A) (divisorialUnit (A := A) (S := S)) =
      logOne (equationUnit (S := S) t) :=
  divisorialLogOne_eq_primeEquations_of_regular t ht (fun i ↦ (IsRegular.of_ne_zero (ht i).ne_zero).left)

/-- In every degree and at every weight the intrinsic pole filtration is
computed by any finite family of prime equations for the complement. -/
theorem divisorialWeight_eq_primeEquations_of_regular_prime_or_unit (ht : ∀ i, Prime (t i) ∨ IsUnit (t i)) (hreg : ∀ i, IsLeftRegular (t i)) (n w : ℕ) :
    weight (K := K) (A := A) (divisorialUnit (A := A) (S := S)) n w =
      weight (equationUnit (S := S) t) n w := by
  unfold weight
  rw [divisorialLogOne_eq_primeEquations_of_regular_prime_or_unit t ht hreg]

theorem divisorialWeight_eq_primeEquations_of_regular (ht : ∀ i, Prime (t i)) (hreg : ∀ i, IsLeftRegular (t i)) (n w : ℕ) :
    weight (K := K) (A := A) (divisorialUnit (A := A) (S := S)) n w =
      weight (equationUnit (S := S) t) n w :=
  divisorialWeight_eq_primeEquations_of_regular_prime_or_unit t (fun i ↦ Or.inl (ht i)) hreg n w

theorem divisorialWeight_eq_primeEquations [IsDomain A] (ht : ∀ i, Prime (t i)) (n w : ℕ) :
    weight (K := K) (A := A) (divisorialUnit (A := A) (S := S)) n w =
      weight (equationUnit (S := S) t) n w :=
  divisorialWeight_eq_primeEquations_of_regular t ht (fun i ↦ (IsRegular.of_ne_zero (ht i).ne_zero).left) n w

end
end BinomialPowerSums.LogBoundary
