import BinomialPowerSums.ComparisonPositiveRational
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! # Linearization of Taylor coefficients on a smooth chart

For positive orders subtract the linear term in the highest unknown
Taylor coefficients. The remainder is built out of lower orders.
Keeping a reserve of weight d at each positive order pays for the
constant factors and for inversion of the Jacobian.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient RelativePeriodAlgebra GeometricObstruction.Ramified.Arithmetic
open scoped Differential Classical
noncomputable section
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)
open MvPolynomial
variable {ι σ : Type} [Fintype σ] (x : ι → A) (e : σ → ι)
  (he : Function.Injective e) (hf : ∀ j, j ∉ Set.range e → P (x j) = 0)
local notation "T" => taylor (functions P hP)

/-- The linear term uses only the variables selected by e. -/
def linearTerm (f : MvPolynomial ι K) (n : ℕ) : A :=
  ∑ i, aeval x (pderiv (e i) f) * T (x (e i)) n

include he hf in
private theorem linearTerm_X (j : ι) (n : ℕ) :
    linearTerm P hP x e (X j) (n+1) = T (x j) (n+1) := by
  unfold linearTerm
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [Finset.sum_eq_single i]
    · rw [pderiv_X_self,map_one,one_mul]
    · intro k _ hne
      rw [pderiv_X_of_ne (he.ne hne.symm),map_zero,zero_mul]
    · exact fun h => (h (Finset.mem_univ i)).elim
  · rw [taylor_vanish P hP (hf j hj)]
    apply Finset.sum_eq_zero
    intro i _
    rw [pderiv_X_of_ne (show j ≠ e i from fun h => hj ⟨_,h.symm⟩),map_zero,zero_mul]

private theorem linearTerm_add (f g : MvPolynomial ι K) (n : ℕ) :
    linearTerm P hP x e (f+g) n =
      linearTerm P hP x e f n + linearTerm P hP x e g n := by
  simp only [linearTerm,map_add,add_mul,Finset.sum_add_distrib]

private theorem linearTerm_mul (f g : MvPolynomial ι K) (n : ℕ) :
    linearTerm P hP x e (f*g) n =
      linearTerm P hP x e f n * aeval x g + aeval x f * linearTerm P hP x e g n := by
  simp only [linearTerm,pderiv_mul,map_mul,map_add,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
    (Finset.sum_congr rfl fun i _ => by ring)

def remainder (f : MvPolynomial ι K) (n : ℕ) : A :=
  T (aeval x f) n - linearTerm P hP x e f n

include he hf in
private theorem remainder_mul_X (f : MvPolynomial ι K) (j : ι) (n : ℕ) :
    remainder P hP x e (f*X j) (n+1) =
      remainder P hP x e f (n+1) * x j +
        ∑ i ∈ Finset.range n, T (aeval x f) (n+1-(i+1)) * T (x j) (i+1) := by
  rw [remainder,remainder,linearTerm_mul,linearTerm_X P hP x e he hf,map_mul,aeval_X,
    taylor_mul,Finset.sum_range_succ,Finset.sum_range_succ',Nat.sub_self,Nat.sub_zero,
    taylor_zero,taylor_zero]
  ring

/-- Conditional bounds up to but excluding order n. -/
def prior (s : Finset A) (d n : ℕ) : Prop :=
  ∀ (j : ι) (i : ℕ), 0 < i → i < n → Weight s (3*d*i-d) (T (x j) i)

private theorem linearTerm_weight (f : MvPolynomial ι K) {s : Finset A} {d m n : ℕ}
    (hs : ∀ i, aeval x (pderiv (e i) f) ∈ s) (ha : prior P hP x s d n)
    (hm : 0 < m) (hlt : m < n) :
    Weight s (3*d*m-d+1) (linearTerm P hP x e f m) := by
  apply Weight.sum
  intro i _
  rw [mul_comm (aeval x _)]
  exact .mul (ha _ _ hm hlt) (.atom _ (hs i))

private theorem le_tripled {m : ℕ} (hm : 0 < m) (d : ℕ) : 3*d ≤ 3*d*m :=
  Nat.le_mul_of_pos_right _ hm

private theorem middle_budget {c d m i n : ℕ} (hm : 0 < m) (hi : 0 < i)
    (he : 3*d*m + 3*d*i = 3*d*n) :
    3*d*m - d + 1 + (3*d*i-d) ≤ 3*d*n - 2*d + c + 1 := by
  have h₁ := le_tripled hm d
  have h₂ := le_tripled hi d
  omega

include he hf in
/-- The cost of the remainder has twice the reserve, up to a fixed
constant depending only on the polynomial. -/
theorem remainder_bound (f : MvPolynomial ι K) :
    ∃ (u : Finset A) (c : ℕ), ∀ s : Finset A, u ⊆ s → ∀ d ≥ c, ∀ n > 0,
      prior P hP x s d n → Weight s (3*d*n - 2*d + c) (remainder P hP x e f n) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨u,c,hu⟩ := Moderate.scalar P hP a
    refine ⟨u,c,fun s hs d hd n hn _ => ?_⟩
    have he' : linearTerm P hP x e (C a) n = 0 := by simp [linearTerm]
    rw [remainder,he',sub_zero,aeval_C]
    have hle : c*n+2*d ≤ 3*d*n := by nlinarith [Nat.mul_le_mul_right n hd]
    exact .raise (by rw [mul_add,mul_one]; omega) ((hu n).mono hs)
  | add f g h₁ h₂ =>
    obtain ⟨u,c,hu⟩ := h₁
    obtain ⟨v,b,hv⟩ := h₂
    refine ⟨u ∪ v,c+b,fun s hs d hd n hn ha => ?_⟩
    have h₃ := hu s (Finset.subset_union_left.trans hs) d (by omega) n hn ha
    have h₄ := hv s (Finset.subset_union_right.trans hs) d (by omega) n hn ha
    rw [remainder,map_add,taylor_add,linearTerm_add,add_sub_add_comm]
    exact .add (.raise (by omega) h₃) (.raise (by omega) h₄)
  | mul_X f j ih =>
    obtain ⟨u,c,hu⟩ := ih
    let v := Finset.univ.image (fun i => aeval x (pderiv (e i) f))
    refine ⟨u ∪ insert (x j) v,c+1,?_⟩
    intro s hs d hd n hn ha
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hh := hu s (Finset.subset_union_left.trans hs) d (by omega)
    have hj : x j ∈ s := hs (Finset.mem_union_right _ (Finset.mem_insert_self ..))
    have hder (i) : aeval x (pderiv (e i) f) ∈ s :=
      hs (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
        (fun i => aeval x (pderiv (e i) f)) (Finset.mem_univ i))))
    rw [remainder_mul_X P hP x e he hf,← Nat.add_assoc]
    apply Weight.add ((hh _ hn ha).mul (.atom _ hj))
    apply Weight.sum
    intro i hi
    have hle := Finset.mem_range.mp hi
    let m := n+1-(i+1)
    have hm : 0 < m := by unfold m; omega
    have hlt : m < n+1 := by unfold m; omega
    have h₁ := hh m hm (fun a k hk h => ha a k hk (h.trans hlt))
    have h₂ := linearTerm_weight P hP x e f hder ha hm hlt
    have hm' := le_tripled hm d
    have h₃ : Weight s (3*d*m - d + 1) (T (aeval x f) m) := by
      have h₄ := Weight.add (Weight.raise (show 3*d*m-2*d+c ≤ 3*d*m-d+1 by omega) h₁) h₂
      rwa [remainder,sub_add_cancel] at h₄
    have h₄ := h₃.mul (ha j (i+1) (Nat.succ_pos i) (by omega))
    have he' : 3*d*m + 3*d*(i+1) = 3*d*(n+1) := by
      rw [← Nat.mul_add,show m + (i+1) = n+1 by unfold m; omega]
    exact .raise (middle_budget (c := c) hm (Nat.succ_pos i) he') h₄

end
end BinomialPowerSums.AffineComparison
