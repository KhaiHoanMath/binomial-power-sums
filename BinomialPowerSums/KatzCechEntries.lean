import BinomialPowerSums.KatzCechQuasiIso

/-!
# Computing with nonnegative Čech coefficients

A total cochain with a complex concentrated in nonnegative degrees is
determined by its entries in natural-number degrees. The differential
has no vertical contribution in form degree zero.
-/
namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite Finset
open KatzTwist (sign)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {X : TopCat.{0}} {σ : Type}
variable (U : σ → Opens X) (A : Cx X) [A.IsStrictlyGE 0] (m : ℤ) (V : Opens X)

theorem neg_entry (t : Finset σ) (k : ℤ) (W : Opens X) (hk : k < 0) (x : Row U A m V) :
    entry U A m V t k W x = 0 := by
  have h := A.isZero_of_isStrictlyGE 0 k hk
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op W))
    (h.eq_of_src (𝟙 _) 0)) (entry U A m V t k W x)

theorem row_ext {x y : Row U A m V}
    (h : ∀ t : Finset σ, t.Nonempty → ∀ n : ℕ, (n:ℤ) + t.card = m+1 →
      entry U A m V t n (V ⊓ region U t) x = entry U A m V t n (V ⊓ region U t) y) : x = y := by
  funext t
  rw [← entry_self U A m V t x,← entry_self U A m V t y]
  have he := degree_eq m t
  generalize hk : m-deg t = k at he ⊢
  cases k with
  | ofNat n => exact h t.val t.prop n (by change (n:ℤ) = _ at he; omega)
  | negSucc n => rw [neg_entry U A m V _ _ _ (by omega),neg_entry U A m V _ _ _ (by omega)]

theorem entry_vert_zero (t : Finset σ) (W : Opens X) (hW : W ≤ V ⊓ region U t)
    (hn : (0:ℤ) + t.card = m+1+1) (x : Row U A m V) :
    entry U A (m+1) V t 0 W (vertical U A m V x) = 0 := by
  rw [entry_vertical U A m V t (-1) 0 W hW (by omega) (by omega),
    neg_entry U A m V _ _ _ (by omega),map_zero,smul_zero]

omit [A.IsStrictlyGE 0] in
theorem entry_vert_succ (t : Finset σ) (W : Opens X) (hW : W ≤ V ⊓ region U t)
    (n : ℕ) (hn : (n:ℤ) + 1 + t.card = m+1+1) (x : Row U A m V) :
    entry U A (m+1) V t ((n+1:ℕ):ℤ) W (vertical U A m V x) =
      ((-1:ℤ)^(t.card-1)) • (A.d n ((n+1:ℕ):ℤ)).hom.app (op W) (entry U A m V t n W x) :=
  entry_vertical U A m V t n ((n+1:ℕ):ℤ) W hW (by omega) (by omega) x

omit [A.IsStrictlyGE 0] in
theorem entry_hor_attach [LinearOrder σ] (t : Finset σ) (W : Opens X)
    (hW : W ≤ V ⊓ region U t) (n : ℕ) (hn : (n:ℤ) + t.card = m+1+1) (x : Row U A m V) :
    entry U A (m+1) V t n W (horizontal U A m V x) = ∑ i ∈ t.attach,
      sign t i.val • entry U A m V (t.erase i.val) n W x := by
  rw [entry_horizontal U A m V t n W hW (by omega),← sum_attach t]

end
end BinomialPowerSums.KatzCech
