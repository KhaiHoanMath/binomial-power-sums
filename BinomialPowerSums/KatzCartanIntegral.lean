import BinomialPowerSums.KatzCartan
import BinomialPowerSums.KatzCartanVertical
import BinomialPowerSums.KatzOrderForms

/-! # Integral Cartan homotopy, uniformly in the prime and degree

Fix affine coordinates and a parameter lift on a smooth chart over ℚ(z).
After enlarging the order of coefficients once, the Euler curvature and
the Cartan operator of a vertical vector field agree modulo p on the full
lattice of relative forms, for every prime. In particular, on forms whose
differential is divisible by p the curvature is an integral coboundary
modulo p. All corrections and primitives stay in the same lattice.
-/

namespace BinomialPowerSums.KatzOrder
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open KaehlerLie KaehlerDifferential UniversalExterior Filter
open LogBoundary (contraction)
open scoped Differential KaehlerDifferential ExteriorAlgebra Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)

variable {A : Type} [CommRing A] [Algebra K A] {s : Finset K} {t : Finset A}
  (L : Lift K A) {p n : ℕ} {V : Derivation K A A}

theorem vertical_exists [Module.Projective A Ω[A⁄K]]
    (ht : Algebra.adjoin K (t : Set A) = ⊤) :
    ∀ᶠ s : Finset K in atTop, RestrictedOrder s →
      Stable s t L.P ∧ ∀ p : ℕ, p.Prime → ∃ V : Derivation K A A, Vertical L s t p V := by
  obtain ⟨W,hW⟩ := vertical_family L ht
  filter_upwards [hW,stable ht L.P L.onBase] with s hw hL
  intro hs
  exact ⟨hL hs.differential,fun p hp => ⟨W p,hw hs.differential p hp
    (fun a ha => hs.all a ha p hp)⟩⟩

theorem power_stable (hs : DifferentialOrder s) (hL : Stable s t L.P)
    {x : ⋀[A]^n Ω[A⁄K]} (hx : x ∈ forms s t n) (i : ℕ) :
    (euler (L.powerConnection n))^[i] x ∈ forms s t n := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply',euler_eq_smul,← IsScalarTower.algebraMap_smul A]
    exact coeff (scalar hs.1) (lie L hL ih)

theorem euler_power_smul (n : ℕ) (a : A) (x : ⋀[A]^n Ω[A⁄K]) :
    euler (L.powerConnection n) (a • x) =
      euler L.functions a • x + a • euler (L.powerConnection n) x := by
  rw [euler_functions,euler_eq_smul,euler_eq_smul]
  change z • L.liePower n (a • x) = _ + a • z • L.liePower n x
  rw [L.liePower_smul,smul_add,mul_smul,IsScalarTower.algebraMap_smul,smul_comm z a]

theorem euler_power_exact (v : Fin n → A) :
    euler (L.powerConnection n) (exactWedge K v) =
      ∑ i, exactWedge K (Function.update v i (euler L.functions (v i))) := by
  rw [euler_eq_smul]
  change z • L.liePower n (exactWedge K v) = _
  rw [L.liePower_exactWedge,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [euler_eq_smul]
  change z • exteriorPower.ιMulti A n (D K A ∘ Function.update v i (L.P (v i))) =
    exteriorPower.ιMulti A n (D K A ∘ Function.update v i (z • L.P (v i)))
  rw [Function.comp_update,Function.comp_update,
    show D K A (z • L.P (v i)) = z • D K A (L.P (v i)) from
      map_smul (D K A).toLinearMap z (L.P (v i)),
    ← IsScalarTower.algebraMap_smul A z (D K A (L.P (v i))),
    AlternatingMap.map_update_smul,IsScalarTower.algebraMap_smul]

private theorem power_exact_mod_aux {R B : Type} [AddCommGroup B]
    (S : Set R) (N : AddSubgroup B) (P : R → R) (T : B →+ B) (w : (Fin n → R) → B)
    (hP : ∀ a ∈ S, P a ∈ S)
    (hw : ∀ u, (∀ i, u i ∈ S) → w u ∈ N)
    (he : ∀ u, T (w u) = ∑ i, w (Function.update u i (P (u i))))
    (hp : p.Prime) {v : Fin n → R} (hv : ∀ i, v i ∈ S) :
    ∃ r ∈ N, T^[p] (w v) = (∑ i, w (Function.update v i (P^[p] (v i)))) + p • r := by
  let Q : S → S := fun a => ⟨P a,hP _ a.prop⟩
  let W : (Fin n → S) → N := fun u => ⟨w (Subtype.val ∘ u),hw _ (fun i => (u i).prop)⟩
  have hW (u : Fin n → S) : T (N.subtype (W u)) =
      ∑ i, N.subtype (W (Function.update u i (Q (u i)))) := by
    change T (w (Subtype.val ∘ u)) = ∑ i, w (Subtype.val ∘ Function.update u i (Q (u i)))
    rw [he]
    simp only [Function.comp_update]
    rfl
  let u : Fin n → S := fun i => ⟨v i,hv i⟩
  obtain ⟨r,hr⟩ := prime_slots_mod (ι := Fin n) Q T N.subtype W hW hp u
  refine ⟨r,r.prop,hr.trans ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : Function.Semiconj (Subtype.val : S → R) Q P := fun _ => rfl
  change w (Subtype.val ∘ Function.update u i (Q^[p] (u i))) = _
  rw [Function.comp_update,h.iterate_right p]
  rfl

private theorem power_exact_mod (hs : DifferentialOrder s) (hL : Stable s t L.P)
    (hp : p.Prime) {v : Fin n → A} (hv : ∀ i, v i ∈ chart s t) :
    ∃ r ∈ forms s t n, (euler (L.powerConnection n))^[p] (exactWedge K v) =
      (∑ i, exactWedge K (Function.update v i ((euler L.functions)^[p] (v i)))) + p • r := by
  exact power_exact_mod_aux (chart s t : Set A) (forms s t n).toAddSubgroup
    (euler L.functions) (euler (L.powerConnection n)) (fun u : Fin n → A => exactWedge K u)
    (fun _ ha => euler_stable L hs hL ha 1) (fun _ hw => wedge hw)
    (euler_power_exact L) hp hv

private theorem power_generator_mod (hs : DifferentialOrder s) (hL : Stable s t L.P)
    (hp : p.Prime) {a : A} (ha : a ∈ chart s t) {v : Fin n → A} (hv : ∀ i, v i ∈ chart s t) :
    ∃ r ∈ forms s t n, curvature (euler (L.powerConnection n)) p (a • exactWedge K v) =
      curvature (euler L.functions) p a • exactWedge K v +
      (∑ i, a • exactWedge K (Function.update v i (curvature (euler L.functions) p (v i)))) +
      p • r := by
  obtain ⟨r,hr,he⟩ := power_exact_mod L hs hL hp hv
  obtain ⟨u,hu,hu'⟩ := prime_action_mod _ _ (· • ·) (euler_power_smul L n) hp a
    (exactWedge K v) (forms s t n).toAddSubgroup
    (fun i j => coeff (euler_stable L hs hL ha i) (power_stable L hs hL (wedge hv) j))
  refine ⟨-(a • r + u),neg_mem ((forms s t n).add_mem (coeff ha hr) hu),?_⟩
  rw [curvature_apply,hu',he,euler_power_smul,euler_power_exact,curvature_apply,
    sub_smul (euler L.functions a) ((euler L.functions)^[p] a) (exactWedge K v)]
  simp only [curvature_apply,exactWedge_update_sub,smul_add,smul_neg,smul_sub,
    Finset.smul_sum,Finset.sum_sub_distrib,smul_comm a p]
  abel

private theorem update_nsmul (v : Fin n → A) (i : Fin n) (p : ℕ) (x : A) :
    exactWedge K (Function.update v i (p • x)) = p • exactWedge K (Function.update v i x) := by
  change exteriorPower.ιMulti A n (D K A ∘ Function.update v i (p • x)) = _
  rw [Function.comp_update,map_nsmul,← Nat.cast_smul_eq_nsmul A p (D K A x),
    AlternatingMap.map_update_smul,Nat.cast_smul_eq_nsmul,← Function.comp_update]
  rfl

private theorem cartan_difference (hV : Vertical L s t p V)
    {a : A} (ha : a ∈ chart s t) {v : Fin n → A} (hv : ∀ i, v i ∈ chart s t) :
    ∃ r ∈ forms s t n, verticalCartan V n (a • exactWedge K v) -
      (curvature (euler L.functions) p a • exactWedge K v +
      ∑ i, a • exactWedge K (Function.update v i (curvature (euler L.functions) p (v i)))) =
      p • r := by
  obtain ⟨b,hb,he⟩ := hV a ha
  choose u hu hu' using fun i => hV (v i) (hv i)
  refine ⟨b • exactWedge K v + ∑ i, a • exactWedge K (Function.update v i (u i)),?_,?_⟩
  · refine add_mem (coeff hb (wedge hv)) ?_
    apply Submodule.sum_mem
    intro i _
    apply coeff ha
    apply wedge
    intro j
    by_cases h : j = i
    · rw [h,Function.update_self]
      exact hu i
    · rw [Function.update_of_ne h]
      exact hv j
  · rw [cartan_generator,add_sub_add_comm,← Finset.sum_sub_distrib,smul_add,Finset.smul_sum,
      ← sub_smul (V a) (curvature (euler L.functions) p a) (exactWedge K v),he,smul_assoc p b]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_sub a (exactWedge K (Function.update v i (V (v i))))
      (exactWedge K (Function.update v i (curvature (euler L.functions) p (v i)))),
      ← exactWedge_update_sub,hu',update_nsmul,smul_comm a p]

/-- The integral homotopy identity in every degree, before imposing a
closedness condition. -/
theorem cartan_integral (hs : DifferentialOrder s) (hL : Stable s t L.P)
    (hp : p.Prime) (hV : Vertical L s t p V)
    {x : ⋀[A]^n Ω[A⁄K]} (hx : x ∈ forms s t n) :
    ∃ y ∈ forms s t n, curvature (euler (L.powerConnection n)) p x =
      verticalCartan V n x + p • y := by
  refine forms_induction (C := fun w => ∃ y ∈ forms s t n,
    curvature (euler (L.powerConnection n)) p w = verticalCartan V n w + p • y) hx ?_ ?_ ?_
  · intro a ha v
    have hv (i : Fin n) : (Subtype.val ∘ v) i ∈ chart s t := coord (v i).prop
    obtain ⟨u,hu,he⟩ := power_generator_mod L hs hL hp ha hv
    obtain ⟨w,hw,hf⟩ := cartan_difference L hV ha hv
    refine ⟨u-w,sub_mem hu hw,?_⟩
    rw [he,smul_sub,← hf]
    abel
  · exact ⟨0,zero_mem _,by simp⟩
  · intro x y hx hy
    obtain ⟨u,hu,he⟩ := hx
    obtain ⟨w,hw,hf⟩ := hy
    refine ⟨u+w,add_mem hu hw,?_⟩
    rw [map_add,map_add,he,hf,smul_add,add_add_add_comm]

/-- A function closed modulo p has Euler curvature divisible by p. -/
theorem cartan_start (hs : DifferentialOrder s) (hL : Stable s t L.P)
    (hp : p.Prime) (hV : Vertical L s t p V)
    {x : ⋀[A]^0 Ω[A⁄K]} (hx : x ∈ forms s t 0)
    {r : ⋀[A]^1 Ω[A⁄K]} (hr : r ∈ forms s t 1)
    (hd : deRhamDifferential (A := K) 0 x = p • r) :
    ∃ y ∈ forms s t 0, curvature (euler (L.powerConnection 0)) p x = p • y := by
  obtain ⟨u,hu,he⟩ := cartan_integral L hs hL hp hV hx
  refine ⟨contraction V 0 r + u,add_mem (contract V (hV.preserves hs hL) hr) hu,he.trans ?_⟩
  change contraction V 0 (deRhamDifferential (A := K) 0 x) + p • u = _
  rw [hd,map_nsmul,smul_add]

/-- On a positive-degree form closed modulo p the curvature is an integral
boundary modulo p, with primitive given by the ordinary contraction. -/
theorem cartan_step (hs : DifferentialOrder s) (hL : Stable s t L.P)
    (hp : p.Prime) (hV : Vertical L s t p V)
    {x : ⋀[A]^(n+1) Ω[A⁄K]} (hx : x ∈ forms s t (n+1))
    {r : ⋀[A]^(n+2) Ω[A⁄K]} (hr : r ∈ forms s t (n+2))
    (hd : deRhamDifferential (A := K) (n+1) x = p • r) :
    ∃ w ∈ forms s t n, ∃ y ∈ forms s t (n+1), curvature (euler (L.powerConnection (n+1))) p x =
      deRhamDifferential (A := K) n w + p • y := by
  obtain ⟨u,hu,he⟩ := cartan_integral L hs hL hp hV hx
  refine ⟨contraction V n x,contract V (hV.preserves hs hL) hx,
    contraction V (n+1) r + u,add_mem (contract V (hV.preserves hs hL) hr) hu,he.trans ?_⟩
  change deRhamDifferential (A := K) n (contraction V n x) +
    contraction V (n+1) (deRhamDifferential (A := K) (n+1) x) + p • u = _
  rw [hd,map_nsmul,smul_add,add_assoc]

end
end BinomialPowerSums.KatzOrder
