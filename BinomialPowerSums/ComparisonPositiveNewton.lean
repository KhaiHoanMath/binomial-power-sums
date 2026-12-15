import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination

/-! # Divided derivatives and the Euler curvature polynomial

If T vₙ = n vₙ + (n+1) vₙ₊₁, then (T − T^p)^b v₀ is p^b times
an integral combination of v₀,…,v_{bp}. Pair vₙ with the function
m ↦ choose m n. On this second component T is multiplication by m.
Fermat's theorem gives divisibility at each m and triangularity gives
divisibility of the individual Newton coefficients.
-/

namespace BinomialPowerSums.AffineComparison.Newton
noncomputable section
open Finset
variable {V : Type} [AddCommGroup V] (T : V →+ V) (v : ℕ → V)
    (hv : ∀ n, T (v n) = n • v n + (n+1 : ℕ) • v (n+1))
    {p b : ℕ}

private abbrev E (V : Type) := V × (ℕ → ℤ)
private def pair (n : ℕ) : E V := (v n,fun m => m.choose n)

private def action : E V →+ E V where
  toFun x := (T x.1,fun m => m * x.2 m)
  map_zero' := Prod.ext (map_zero _) (funext fun _ => mul_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (funext fun _ => mul_add ..)

private def span (d : ℕ) : Submodule ℤ (E V) :=
  Submodule.span ℤ (Set.range fun i : Fin (d+1) => pair v i.val)

private theorem mem {n d : ℕ} (h : n ≤ d) : pair v n ∈ span v d :=
  Submodule.subset_span ⟨⟨n,Nat.lt_succ_of_le h⟩,rfl⟩

private theorem mono {d e : ℕ} (h : d ≤ e) : span v d ≤ span v e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact mem v ((Nat.le_of_lt_succ i.isLt).trans h)

include hv in
private theorem action_pair (n : ℕ) :
    action T (pair v n) = n • pair v n + (n+1 : ℕ) • pair v (n+1) := by
  refine Prod.ext (hv n) (funext fun m => ?_)
  change (m : ℤ) * m.choose n =
    n • (m.choose n : ℤ) + (n+1 : ℕ) • (m.choose (n+1) : ℤ)
  rw [nsmul_eq_mul,nsmul_eq_mul]
  have h := congrArg Nat.cast (α := ℕ) (β := ℤ) (Nat.add_one_mul_choose_eq m n)
  rw [Nat.choose_succ_succ'] at h
  push_cast at *
  linear_combination h

include hv in
private theorem action_mem {d : ℕ} {x : E V} (hx : x ∈ span v d) :
    action T x ∈ span v (d+1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [action_pair T v hv]
    exact (span v _).add_mem ((span v _).toAddSubgroup.nsmul_mem (mem v i.isLt.le) _)
      ((span v _).toAddSubgroup.nsmul_mem (mem v i.isLt) _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ h => rw [map_zsmul]; exact Submodule.smul_mem _ a h

include hv in
private theorem pow_mem {d : ℕ} {x : E V} (hx : x ∈ span v d) (k : ℕ) :
    (action T)^[k] x ∈ span v (d+k) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact action_mem T v hv ih

private def op (p : ℕ) (x : E V) : E V := action T x - (action T)^[p] x

include hv in
private theorem op_mem (hp : p.Prime) (b : ℕ) :
    (op T p)^[b] (pair v 0) ∈ span v (b*p) := by
  induction b with
  | zero =>
    rw [Function.iterate_zero_apply,zero_mul]
    exact mem v le_rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    exact (span v _).sub_mem (mono v (Nat.add_le_add_left hp.one_le _) (action_mem T v hv ih))
      (pow_mem T v hv ih p)

private theorem iterate_snd (x : E V) (k m : ℕ) :
    ((action T)^[k] x).2 m = (m : ℤ)^k * x.2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (m : ℤ) * ((action T)^[k] x).2 m = _
    rw [ih,pow_succ']
    ring

private theorem op_snd (b p m : ℕ) :
    ((op T p)^[b] (pair v 0)).2 m = ((m : ℤ) - (m : ℤ)^p)^b := by
  induction b with
  | zero => simp [pair]
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    let x := (op T p)^[b] (pair v 0)
    change (m : ℤ) * x.2 m - ((action T)^[p] x).2 m = _
    rw [iterate_snd, ← sub_mul,show x.2 m = _ from ih,pow_succ']

private theorem triangular {d : ℕ} (c : Fin (d+1) → ℤ) (a : ℤ)
    (h : ∀ m : ℕ, a ∣ ∑ i, c i * m.choose i.val) (n : Fin (d+1)) : a ∣ c n := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    have hn := h n.val
    rw [← add_sum_erase _ _ (mem_univ n),Nat.choose_self,Nat.cast_one,mul_one] at hn
    refine (dvd_add_left ?_).mp hn
    apply dvd_sum
    intro i hi
    rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with hlt|hgt
    · exact dvd_mul_of_dvd_left (ih i hlt) _
    · rw [Nat.choose_eq_zero_of_lt hgt,Nat.cast_zero,mul_zero]
      exact dvd_zero _

include hv in
theorem expansion (hp : p.Prime) (b : ℕ) :
    ∃ c : Fin (b*p+1) → ℤ,
      (fun x => T x - T^[p] x)^[b] (v 0) =
        p^b • ∑ i, c i • v i.val := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (op_mem T v hv hp b)
  have hs (m : ℕ) : (p : ℤ)^b ∣ ∑ i, a i * m.choose i.val := by
    have h := congrArg (fun y : E V => y.2 m) ha
    simp only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply] at h
    change (∑ i, a i • (m.choose i.val : ℤ)) = _ at h
    simp only [zsmul_eq_mul,Int.cast_id] at h
    rw [h,op_snd]
    exact pow_dvd_pow_of_dvd (Int.ModEq.pow_prime_eq_self hp (m : ℤ)).dvd b
  choose c hc using fun i => triangular a ((p : ℤ)^b) hs i
  have he : Function.Semiconj Prod.fst (op T p) (fun x => T x - T^[p] x) := by
    have hi : Function.Semiconj Prod.fst (action T) T := fun _ => rfl
    intro x
    exact congrArg (T x.1 - ·) (hi.iterate_right p x)
  refine ⟨c,?_⟩
  have h := congrArg Prod.fst ha
  rw [he.iterate_right b] at h
  simp only [Prod.fst_sum,Prod.smul_fst,pair,hc,mul_smul,← Finset.smul_sum] at h
  simpa only [← Nat.cast_pow,natCast_zsmul] using h.symm

end
end BinomialPowerSums.AffineComparison.Newton
