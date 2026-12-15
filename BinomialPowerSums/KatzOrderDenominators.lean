import BinomialPowerSums.KatzOrderPresheaf

/-!
# Clearing denominators over a fixed order

The coefficient order need only contain the parameter. After choosing
coordinates, every rational form can be made integral by multiplication
by a single nonzero element of the order. The coordinate wedges always
stay fixed, so only their coefficients require denominators.
-/

namespace BinomialPowerSums.KatzOrder

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 10000
local notation "K" => RatFunc ℚ

variable {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {s : Finset K} {t : Finset A} {u : Finset B}

open UniversalExterior KaehlerDifferential ProductLogResidue.SplitLaurent Function
open scoped ExteriorAlgebra
variable {n : ℕ}

local notation "inc" => (algebraMap (Polynomial ℚ) K)

private theorem clear_polynomial (hs : RatFunc.X ∈ orderRing s) (f : Polynomial ℚ) :
    ∃ c ∈ orderRing s, c ≠ 0 ∧ c * inc f ∈ orderRing s := by
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨a.den,natCast_mem _ _,Nat.cast_ne_zero.mpr a.den_ne_zero,?_⟩
    have he := congrArg ((algebraMap (Polynomial ℚ) K).comp Polynomial.C) (Rat.den_mul_eq_num a)
    rw [map_mul,map_natCast,map_intCast] at he
    rw [show (a.den : K) * inc (Polynomial.C a) = a.num from he]
    exact intCast_mem _ _
  | add f g hf hg =>
    obtain ⟨c,hc,hc₀,hf⟩ := hf
    obtain ⟨d,hd,hd₀,hg⟩ := hg
    refine ⟨c*d,mul_mem hc hd,mul_ne_zero hc₀ hd₀,?_⟩
    rw [map_add,mul_add,mul_assoc,mul_left_comm c d (inc f),mul_assoc]
    exact add_mem (mul_mem hd hf) (mul_mem hc hg)
  | monomial n a ih =>
    obtain ⟨c,hc,hc₀,hf⟩ := ih
    refine ⟨c,hc,hc₀,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,RatFunc.algebraMap_X,← mul_assoc]
    exact mul_mem hf hs

theorem rational_denominator (hs : RatFunc.X ∈ orderRing s) (a : K) :
    ∃ c ∈ orderRing s, c ≠ 0 ∧ c * a ∈ orderRing s := by
  induction a using RatFunc.induction_on with
  | f f g hg =>
    obtain ⟨c,hc,hc₀,hf⟩ := clear_polynomial hs f
    obtain ⟨d,hd,hd₀,hg'⟩ := clear_polynomial hs g
    have hg₀ : inc g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    refine ⟨c*(d*inc g),mul_mem hc hg',mul_ne_zero hc₀ (mul_ne_zero hd₀ hg₀),?_⟩
    rw [mul_assoc,mul_assoc d,mul_div_cancel₀ _ hg₀,mul_left_comm]
    exact mul_mem hd hf

theorem function_denominator (hs : RatFunc.X ∈ orderRing s)
    (ht : Algebra.adjoin K (t : Set A) = ⊤) (a : A) :
    ∃ c ∈ orderRing s, c ≠ 0 ∧ algebraMap K A c * a ∈ chart s t := by
  have ha : a ∈ Algebra.adjoin K (t : Set A) := by rw [ht]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨1,one_mem _,one_ne_zero,by rw [map_one,one_mul]; exact coord hx⟩
  | algebraMap a =>
    obtain ⟨c,hc,hc₀,ha⟩ := rational_denominator hs a
    exact ⟨c,hc,hc₀,by rw [← map_mul]; exact scalar ha⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,hc,hc₀,hx⟩ := hx
    obtain ⟨d,hd,hd₀,hy⟩ := hy
    refine ⟨c*d,mul_mem hc hd,mul_ne_zero hc₀ hd₀,?_⟩
    rw [map_mul,mul_add,mul_assoc,mul_left_comm _ _ x,mul_assoc]
    exact add_mem (mul_mem (scalar hd) hx) (mul_mem (scalar hc) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨c,hc,hc₀,hx⟩ := hx
    obtain ⟨d,hd,hd₀,hy⟩ := hy
    refine ⟨c*d,mul_mem hc hd,mul_ne_zero hc₀ hd₀,?_⟩
    rw [map_mul,mul_mul_mul_comm]
    exact mul_mem hx hy

theorem form_denominator (hs : RatFunc.X ∈ orderRing s)
    (ht : Algebra.adjoin K (t : Set A) = ⊤) (w : ⋀[A]^n Ω[A⁄K]) :
    ∃ c : orderRing s, c.val ≠ 0 ∧ c.val • w ∈ forms s t n := by
  obtain ⟨u,hu⟩ := (defined_form ht w).exists
  refine forms_induction (C := fun x =>
    ∃ c : orderRing s, c.val ≠ 0 ∧ c.val • x ∈ forms s t n) hu ?_ ?_ ?_
  · intro a _ v
    obtain ⟨c,hc,hc₀,ha⟩ := function_denominator hs ht a
    refine ⟨⟨c,hc⟩,hc₀,?_⟩
    rw [← IsScalarTower.algebraMap_smul A,← mul_smul]
    exact coeff ha (wedge (fun i => coord (v i).prop))
  · exact ⟨1,one_ne_zero,by rw [smul_zero]; exact zero_mem _⟩
  · rintro x y ⟨c,hc,hx⟩ ⟨d,hd,hy⟩
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    change (c.val*d.val) • (x+y) ∈ _
    rw [smul_add,mul_smul,mul_smul,smul_comm c.val d.val x]
    apply add_mem
    · rw [← IsScalarTower.algebraMap_smul A]
      exact coeff (scalar d.prop) hx
    · rw [← IsScalarTower.algebraMap_smul A]
      exact coeff (scalar c.prop) hy

theorem ProjectiveAtlas.lattice_denominator {σ : Type} [Fintype σ] [LinearOrder σ]
    (P : ProjectiveAtlas σ) {U : Finset σ} (hs : RatFunc.X ∈ orderRing s) (hU : U.Nonempty)
    (w : ⋀[P.A U]^n Ω[P.A U⁄K]) :
    ∃ c : orderRing s, c.val ≠ 0 ∧ c.val • w ∈ P.lattice s n U := by
  obtain ⟨c,hc,hw⟩ := form_denominator hs (P.generate_coordinates hU) w
  exact ⟨c,hc,(P.mem_lattice hU).mpr hw⟩

end
end BinomialPowerSums.KatzOrder
