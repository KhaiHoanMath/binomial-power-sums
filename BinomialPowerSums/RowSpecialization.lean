import BinomialPowerSums.Telescoping
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Germ.Basic

/-! # Specializing formal row certificates away from finitely many poles -/

noncomputable section
namespace BinomialPowerSums.Telescoping

open Polynomial Filter Finset
open scoped BigOperators

/-- Evaluate the coefficient parameter at half a natural row index. -/
def atRow (N : ℕ) (a : K) : ℚ := RatFunc.eval (RingHom.id ℚ) ((N:ℚ)/2) a

private theorem avoids {P : Polynomial ℚ} (hP : P ≠ 0) :
    ∀ᶠ N : ℕ in atTop, P.eval ((N:ℚ)/2) ≠ 0 := by
  have h : Function.Injective (fun N : ℕ => (N:ℚ)/2) := by
    intro i j he
    have h' : (i:ℚ) = (j:ℚ) := by dsimp at he; linarith
    exact_mod_cast h'
  exact atTop_le_cofinite ((Polynomial.finite_setOfPred_isRoot hP).preimage h.injOn).compl_mem_cofinite

theorem eventually_atRow_ne_zero {a : K} (ha : a ≠ 0) :
    ∀ᶠ N : ℕ in atTop, atRow N a ≠ 0 := by
  filter_upwards [avoids (RatFunc.num_ne_zero ha), avoids a.denom_ne_zero] with N hn hd
  exact div_ne_zero hn hd

abbrev PolyGerm := Germ (atTop : Filter ℕ) (Polynomial ℚ)

private def coeffToGerm : K →+* PolyGerm where
  toFun a := Germ.ofFun (fun N : ℕ => Polynomial.C (atRow N a))
  map_one' := by
    apply Germ.coe_eq.mpr
    simp [atRow]
  map_zero' := by
    apply Germ.coe_eq.mpr
    simp [atRow]
  map_add' x y := by
    apply Germ.coe_eq.mpr
    filter_upwards [avoids x.denom_ne_zero, avoids y.denom_ne_zero] with n hx hy
    change C (atRow n (x+y)) = C (atRow n x) + C (atRow n y)
    rw [atRow, RatFunc.eval_add _ _ hx hy, map_add]
    rfl
  map_mul' x y := by
    apply Germ.coe_eq.mpr
    filter_upwards [avoids x.denom_ne_zero, avoids y.denom_ne_zero] with n hx hy
    change C (atRow n (x*y)) = C (atRow n x) * C (atRow n y)
    rw [atRow, RatFunc.eval_mul _ _ hx hy, map_mul]
    rfl

private def polyGerm : Polynomial K →+* PolyGerm :=
  Polynomial.eval₂RingHom coeffToGerm (Germ.ofFun (fun _ : ℕ => (X : Polynomial ℚ)))

private abbrev H := Germ.coeRingHom (atTop : Filter ℕ) (R := Polynomial ℚ)

private theorem image_C (x : K) : polyGerm (C x) = H (fun n => C (atRow n x)) :=
  Polynomial.eval₂_C _ _
private theorem image_X : polyGerm X = H (fun _ => (X : Polynomial ℚ)) :=
  Polynomial.eval₂_X _ _

private def specialize (P : Polynomial K) (N : ℕ) : Polynomial ℚ :=
  P.sum (fun k a => monomial k (atRow N a))

private theorem germ_sum {ι : Type*} (F : Finset ι) (v : ι → ℕ → Polynomial ℚ) :
    ∑ i ∈ F, (Germ.ofFun (v i) : PolyGerm) = Germ.ofFun (fun n => ∑ i ∈ F, v i n) := by
  change ∑ i ∈ F, (Germ.coeAddHom (atTop : Filter ℕ)) (v i) = _
  rw [← map_sum]
  apply congrArg (fun x : ℕ → Polynomial ℚ => (Germ.ofFun x : PolyGerm))
  funext n
  simp

private theorem polyGerm_eq (P : Polynomial K) :
    polyGerm P = Germ.ofFun (specialize P) := by
  calc
    _ = polyGerm (∑ i ∈ P.support, C (P.coeff i) * X^i) := congrArg polyGerm P.as_sum_support_C_mul_X_pow
    _ = ∑ i ∈ P.support, (Germ.ofFun (fun N => monomial i (atRow N (P.coeff i))) : PolyGerm) := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_mul, map_pow]
      rw [image_C, image_X]
      apply Germ.coe_eq.mpr
      apply Eventually.of_forall
      intro n
      exact C_mul_X_pow_eq_monomial
    _ = _ := germ_sum _ _

private theorem specialize_coeff (P : Polynomial K) (N k : ℕ) :
    (specialize P N).coeff k = atRow N (P.coeff k) := by
  classical
  simp only [specialize, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk]
    simp [atRow]

private theorem specialize_contract (P : Polynomial K) (N : ℕ) :
    specialize (contract 2 P) N = contract 2 (specialize P N) := by
  ext k
  simp [specialize_coeff, coeff_contract (by decide : 2 ≠ 0)]

private theorem polyGerm_contract (P : Polynomial K) :
    polyGerm (contract 2 P) = Germ.map (contract 2) (polyGerm P) := by
  rw [polyGerm_eq, polyGerm_eq, Germ.map_coe]
  exact congrArg (fun f : ℕ → Polynomial ℚ => (Germ.ofFun f : PolyGerm))
    (funext (specialize_contract P))

/-- Polynomial factor for rewriting a downward row shift against the top
binomial row. -/
def falling {F : Type*} [Field F] (A : F) (r j : ℕ) : Polynomial F :=
  (∏ l ∈ range j, (C (A-l) - X))^r

private theorem half_image : polyGerm (C halfRow) = H (fun N => C ((N:ℚ)/2)) := by
  rw [image_C]
  simp [atRow, halfRow]
private theorem rational_image (a : ℚ) :
    polyGerm (C (RatFunc.C a)) = H (fun _ => C a) := by
  rw [image_C]
  simp only [atRow, RatFunc.eval_C, RingHom.id_apply]
private theorem nat_image (l : ℕ) : polyGerm (C (l:K)) = H (fun _ => C (l:ℚ)) := by
  simpa only [map_natCast] using rational_image (l:ℚ)

private theorem germ_falling (r j : ℕ) :
    polyGerm (falling halfRow r j) =
      Germ.ofFun (fun N : ℕ => falling ((N:ℚ)/2) r j) := by
  let a : ℕ → Polynomial ℚ := fun N => C ((N:ℚ)/2)
  let x : ℕ → Polynomial ℚ := fun _ => X
  let l (i : ℕ) : ℕ → Polynomial ℚ := fun _ => C (i:ℚ)
  have he : (fun N : ℕ => falling ((N:ℚ)/2) r j) =
      (∏ i ∈ range j, (a-l i-x))^r := by
    funext n
    simp [falling, a, l, x, Finset.prod_apply]
  change _ = H _
  rw [he]
  simp only [falling, map_pow, map_prod, map_sub, half_image, nat_image, image_X, a, l, x]

private theorem germ_symbol (r j : ℕ) :
    polyGerm (symbol r j) = Germ.ofFun (fun N : ℕ =>
      (X+C ((N:ℚ)/2))^r * (X-C (1/2:ℚ))^j) := by
  let a : ℕ → Polynomial ℚ := fun N => C ((N:ℚ)/2)
  let x : ℕ → Polynomial ℚ := fun _ => X
  let h : ℕ → Polynomial ℚ := fun _ => C (1/2:ℚ)
  have he : (fun N : ℕ => (X+C ((N:ℚ)/2))^r*(X-C (1/2:ℚ))^j) =
      (x+a)^r*(x-h)^j := by rfl
  have hhalf : polyGerm (C (1/2 : K)) = H h := by
    simpa only [map_div₀, map_one, map_ofNat] using rational_image (1/2)
  change _ = H _
  rw [he]
  simp only [symbol, map_mul, map_add, map_sub, map_pow, image_X, half_image, hhalf, a, x, h]

private theorem germ_scalar_contract (a : K) (P : Polynomial K) (v : ℕ → Polynomial ℚ)
    (hv : polyGerm P = Germ.ofFun v) :
    polyGerm (a • contract 2 P) = (Germ.ofFun (fun N => atRow N a • contract 2 (v N)) : PolyGerm) := by
  rw [Polynomial.smul_eq_C_mul, map_mul, image_C, polyGerm_contract, hv, Germ.map_coe]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro N
  exact (Polynomial.smul_eq_C_mul _).symm

/-- For all sufficiently large integer rows the same nonzero vector of
rational-function coefficients specializes the symbolic relation to an
identity of polynomials over the rational numbers. -/
theorem specialized_certificate (r parity : ℕ) (hr : 0 < r) (hp : parity ≤ 1) :
    ∃ c : Fin (width r parity + 1) → K, (∃ i, c i ≠ 0) ∧
      ∃ d : ℕ →₀ K, (∀ k < width r parity, d k = 0) ∧
      ∀ᶠ N : ℕ in atTop,
        ∑ i, atRow N (c i) • contract 2 (falling ((N:ℚ)/2) r ((2-parity)*i.val)) =
        ∑ k ∈ d.support, atRow N (d k) • contract 2
          (((X+C ((N:ℚ)/2))^r) * ((X-C (1/2:ℚ))^(certificateIndex r parity k))) := by
  let F (i : Fin (width r parity+1)) := falling halfRow r ((2-parity)*i.val)
  obtain ⟨c,d,hc,hd,he⟩ := certificate_relation r parity hr hp F
  refine ⟨c,hc,d,hd,?_⟩
  have hs := congrArg polyGerm he
  change polyGerm (∑ i, c i • contract 2 (F i)) =
    polyGerm (∑ k ∈ d.support, d k • contract 2 (symbol r (certificateIndex r parity k))) at hs
  rw [map_sum, map_sum] at hs
  have h1 i := germ_scalar_contract (c i) _ _ (germ_falling r ((2-parity)*i.val))
  have h2 k := germ_scalar_contract (d k) _ _ (germ_symbol r (certificateIndex r parity k))
  simp only [F, h1, h2, germ_sum] at hs
  exact Germ.coe_eq.mp hs

end BinomialPowerSums.Telescoping
