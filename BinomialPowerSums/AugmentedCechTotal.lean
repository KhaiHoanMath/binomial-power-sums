import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

/-! # Totalization of augmented exact Čech rows

We write a total cochain in decreasing Čech degree. Its first component
can be removed by a horizontal primitive. Iterating proves that the total
of an augmented first-quadrant double complex with exact rows is acyclic.
The vertical differential below includes the usual sign in Čech degree.
-/

namespace BinomialPowerSums.CechTotal
noncomputable section
universe u

variable (C : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (C p q)]

/-- A diagonal beginning in vertical degree q. -/
def Diagonal : ℕ → ℕ → Type u
  | 0, q => C 0 q
  | n+1, q => C (n+1) q × Diagonal n (q+1)

instance instDiagGroup : (n q : ℕ) → AddCommGroup (Diagonal C n q)
  | 0, q => inferInstanceAs (AddCommGroup (C 0 q))
  | n+1, q => by
    letI := instDiagGroup n (q+1)
    exact inferInstanceAs (AddCommGroup (C (n+1) q × Diagonal C n (q+1)))

/-- Include the term of highest Čech degree into its diagonal. -/
def top : (n q : ℕ) → C n q →+ Diagonal C n q
  | 0, _ => AddMonoidHom.id _
  | _+1, _ => (AddMonoidHom.id _).prod 0

variable (h : ∀ p q, C p q →+ C (p+1) q) (v : ∀ p q, C p q →+ C p (q+1))

/-- The signed total differential, with the Čech differential first. -/
def d : (n q : ℕ) → Diagonal C n q →+ Diagonal C (n+1) q
  | 0, q => (h 0 q).prod (v 0 q)
  | n+1, q => ((h (n+1) q).comp (AddMonoidHom.fst ..)).prod
      (((top C (n+1) (q+1)).comp ((v (n+1) q).comp (AddMonoidHom.fst ..))) +
        ((d n (q+1)).comp (AddMonoidHom.snd ..)))

theorem d_top (n q : ℕ) (x : C n q) : d C h v n q (top C n q x) =
    (h n q x, top C n (q+1) (v n q x)) := by
  cases n with
  | zero => rfl
  | succ n => change (_, _ + d C h v n (q+1) 0) = _; rw [map_zero, add_zero]; rfl

variable (hh : ∀ p q x, h (p+1) q (h p q x) = 0)
  (vv : ∀ p q x, v p (q+1) (v p q x) = 0)
  (hv : ∀ p q x, v (p+1) q (h p q x) + h p (q+1) (v p q x) = 0)

include hh vv hv in
theorem d_squared (n q : ℕ) (x : Diagonal C n q) : d C h v (n+1) q (d C h v n q x) = 0 := by
  induction n generalizing q with
  | zero =>
    change ((h 1 q (h 0 q x)), (v 1 q (h 0 q x), 0) + (h 0 (q+1) (v 0 q x), v 0 (q+1) (v 0 q x))) = _
    exact Prod.ext (hh ..) (Prod.ext (hv ..) (by change 0 + v 0 (q+1) (v 0 q x) = 0; rw [zero_add]; exact vv 0 q x))
  | succ n ih =>
    obtain ⟨a, b⟩ := x
    apply Prod.ext (hh (n+1) q a)
    change top C (n+2) (q+1) (v (n+2) q (h (n+1) q a)) +
      d C h v (n+1) (q+1) (top C (n+1) (q+1) (v (n+1) q a) + d C h v n (q+1) b) = 0
    rw [map_add, ih, add_zero, d_top, vv, map_zero]
    exact Prod.ext (hv ..) (zero_add _)

include hh vv hv in
/-- Row exactness and injectivity of the augmentation imply total exactness.
The proof removes the component of largest Čech degree and descends one step. -/
theorem cocycle_is_boundary
    (inj : ∀ q, Function.Injective (h 0 q))
    (ex : ∀ p q (a : C (p+1) q), h (p+1) q a = 0 → ∃ b, h p q b = a)
    (n q : ℕ) (x : Diagonal C (n+1) q) (hx : d C h v (n+1) q x = 0) :
    ∃ y : Diagonal C n q, d C h v n q y = x := by
  induction n generalizing q with
  | zero =>
    obtain ⟨a, b⟩ := x
    obtain ⟨y, hy⟩ := ex 0 q a (congrArg Prod.fst hx)
    refine ⟨y, Prod.ext hy ?_⟩
    apply inj (q+1)
    have e : v 1 q a + h 0 (q+1) b = 0 := congrArg (fun t => t.2.1) hx
    have e' := hv 0 q y
    rw [hy] at e'
    exact add_left_cancel (e'.trans e.symm)
  | succ n ih =>
    obtain ⟨a, b⟩ := x
    obtain ⟨y, hy⟩ := ex (n+1) q a (congrArg Prod.fst hx)
    let b' := b - top C (n+1) (q+1) (v (n+1) q y)
    have hz : d C h v (n+1) (q+1) b' = 0 := by
      have e : top C (n+2) (q+1) (v (n+2) q a) + d C h v (n+1) (q+1) b = 0 := congrArg Prod.snd hx
      have e' := congrArg Prod.snd (d_squared C h v hh vv hv (n+1) q (top C (n+1) q y))
      rw [d_top, hy] at e'
      change top C (n+2) (q+1) (v (n+2) q a) +
        d C h v (n+1) (q+1) (top C (n+1) (q+1) (v (n+1) q y)) = 0 at e'
      exact (map_sub ..).trans (sub_eq_zero.mpr (add_left_cancel (e.trans e'.symm)))
    obtain ⟨z, hz'⟩ := ih (q+1) b' hz
    refine ⟨(y, z), Prod.ext hy ?_⟩
    change top C (n+1) (q+1) (v (n+1) q y) + d C h v n (q+1) z = b
    rw [hz']
    dsimp [b']
    abel

end
end BinomialPowerSums.CechTotal
