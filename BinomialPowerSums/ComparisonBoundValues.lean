import BinomialPowerSums.ComparisonBoundLine

/-!
# Uniform integrality of periods on a punctured line

For each functional on degree-one cohomology, only the finitely
many values on logarithmic forms need to be tested. The reduction
does not depend on the degree of the original representative.
-/

namespace BinomialPowerSums.AffineComparison

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius Filter
open CategoryTheory
open UniversalExterior KaehlerDifferential RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Classical
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] baseAlgebra HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace PartialFractions

variable {A : Type} [CommRing A] [Algebra K A] {I : Type}


variable {a : I → K} {x : A} {y : I → A} {p : ℕ} [Fact p.Prime]

theorem good_zero : Good p (baseMap (0 : K)) := by
  simpa using (Good.int (p:=p) 0)

theorem good_int_multiple {u : K} (h : Good p (baseMap u)) (n : ℤ) :
    Good p (baseMap (n • u)) := by
  rw [zsmul_eq_mul,map_mul]
  exact (Good.int n).mul h

variable (h : Line a x y) {F : Module.Dual K (Rel A 1)}
  (hF : ∀ w : A, F (dx w) = 0) (hy : ∀ i, Good p (baseMap (F (y i • dx x))))

include h hF hy in
theorem Line.reduced_values {u : A} (hu : Reduced (generators x y) p u) :
    Good p (baseMap (F (u • dx x))) := by
  induction hu with
  | one => rw [one_smul,hF]; exact good_zero
  | pow i n =>
    cases i with
    | none => rw [generators,positive_powers hF]; exact good_zero
    | some i =>
      rw [generators]
      match n with
      | 0 => rw [pow_zero,one_smul,hF]; exact good_zero
      | 1 => rw [pow_one]; exact hy i
      | n+2 => rw [negative_powers hF (h.inverse i)]; exact good_zero
  | add _ _ h g =>
    rw [add_smul,map_add,map_add]
    exact h.add g
  | @smul c b hc _ ih =>
    rw [smul_assoc,map_smul,smul_eq_mul,map_mul]
    exact hc.mul ih

include h hF hy in
theorem Line.form_values {s : Finset A}
    (hs : ∀ w ∈ s, Active (generators x y) p w)
    (hd : ∀ w ∈ s, ∃ b, D K A w = b • D K A x ∧ Active (generators x y) p b)
    (m : ℕ) (u : Rel A 1) (hu : u ∈ formsAt s m 1) :
    Good p (baseMap (F u)) := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b,v,hb,hv,rfl⟩ := hz
    obtain ⟨e,he,ha⟩ := hd _ (hv 0)
    rw [one_form he,smul_smul]
    exact h.reduced_values hF hy ((Active.weight hs hb).mul ha).reduced
  | zero => rw [map_zero]; exact good_zero
  | add _ _ _ _ h g =>
    rw [map_add,map_add]
    exact h.add g
  | smul n _ _ h =>
    rw [map_zsmul]
    exact good_int_multiple h n

variable [Finite I] {P : ℕ → ℕ}

include h in
theorem Line.uniform (hp : Primes P) (f : Module.Dual K (H A 0)) (s : Finset A) :
    ∀ᶠ n in atTop, ∀ m, ∀ u : cycles A 0, u.val ∈ formsAt s m 1 →
      Good (P n) (baseMap (f (classOf A 0 u))) := by
  obtain ⟨F,hf,hF⟩ := extend f
  choose b hb using h.derivative
  have hs := (eventually_all_finset s).mpr fun w _ => eventually_active hp h.formula h.span w
  have hd := (eventually_all_finset s).mpr fun w _ =>
    eventually_active hp h.formula h.span (b w)
  have hy := eventually_all.mpr fun i => hp.rational (F (y i • dx x))
  filter_upwards [hs,hd,hy] with n hs hd hy m u hu
  have : Fact (P n).Prime := ⟨hp.prime n⟩
  rw [← hf]
  exact h.form_values hF hy hs (fun w hw => ⟨_,hb w,hd w hw⟩) m u.val hu

end PartialFractions

end
end BinomialPowerSums.AffineComparison
