import BinomialPowerSums.KatzIntegralAction

/-!
# Passing from integral Cartan identities to the total complex

The sign of the vertical differential is a unit of square one. Applying
it to a local primitive gives the correct primitive for the total
differential in the same Čech degree.
-/

namespace BinomialPowerSums.Katz

open Finset KatzTwist KatzCoherent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {σ R : Type} [LinearOrder σ] [CommRing R]

namespace Operators

variable {F : ℕ → Presheaf σ R} {m : ℤ} {s : Finset σ} {n : ℕ}
variable (O : Operators F) {j p : ℕ}

structure Valid (j : ℕ) : Prop where
  square : ∀ x, O.diff j (O.prev j x) = 0
  closed : ∀ x, O.diff j x = 0 → O.diff j (O.action j x) = 0

variable {O}

def band (h : O.Valid j) :
    Band (Term F ((j:ℤ)-1)) (Term F j) (Term F ((j:ℤ)+1)) where
  left := (O.prev j).toAddMonoidHom
  right := (O.diff j).toAddMonoidHom
  T := O.action j
  complex := h.square
  closed := h.closed

def diagonal (h : O.Valid j) : Diagonal (band h) j where
  deg := depth
  high := by
    intro s hs x
    apply fiber_ext
    intro n hn
    unfold depth at hs
    omega
  d := O.fromPrev j
  δ s := (O.vert j s).toAddMonoidHom
  L := O.localLie j
  left := O.prev_triangular _
  right := O.d_triangular _
  lie := O.triangular _

theorem sign_sign {A : Type} [AddCommGroup A] (n : ℕ) (x : A) :
    ((-1:ℤ)^n) • (((-1:ℤ)^n) • x) = x := by
  rw [← mul_smul,← mul_pow]
  simp

theorem local_iterate (O : Operators F) (x : Fiber F m s) (p n : ℕ) :
    (diffPower (O.localLie m s) p x).val n = diffPower (O.L s n) p (x.val n) := by
  have it (k : ℕ) : ((O.localLie m s)^[k] x).val n = (O.L s n)^[k] (x.val n) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (O.L s n),
        O.local_apply,ih]
  exact congrArg (O.L s n (x.val n) - ·) (it p)

theorem local_closed (O : Operators F) (x : Fiber F m s)
    (e : (n:ℤ) + s.card = m+1) (hd : ∃ y, O.vert m s x = p • y) :
    ∃ y, O.d s n (x.val n) = p • y := by
  obtain ⟨y,hy⟩ := hd
  have h := O.vert_succ x (n:=n) (by omega)
  rw [hy] at h
  change p • y.val (n+1) = _ at h
  exact ⟨(-1:ℤ)^depth s • y.val (n+1),by rw [smul_comm, h, sign_sign]⟩


theorem local_of_cartan (h : O.Valid j) (hc : O.Cartan p) :
    (diagonal h).Local p := by
  intro s hs x hd
  change depth s ≤ j at hs
  change ∃ y, O.vert j s x = p • y at hd
  change ∃ a w, diffPower (O.localLie j s) p x = O.fromPrev j s a + p • w
  rcases s.eq_empty_or_nonempty with rfl|hs'
  · refine ⟨0,0,fiber_ext ?_⟩
    intro n _
    exact (O.empty n _).trans (O.empty n _).symm
  have e : ((j-depth s : ℕ):ℤ) + s.card = (j:ℤ)+1 := by
    have ht := card_pos.mpr hs'
    unfold depth at *
    omega
  generalize j - depth s = n at e
  have hdx := O.local_closed x e hd
  cases n with
  | zero =>
    obtain ⟨w,hw⟩ := (hc s hs').1 _ hdx
    refine ⟨0,single (F:=F) (j:ℤ) w,?_⟩
    rw [map_zero,zero_add]
    apply fiber_ext
    intro n hn
    obtain rfl : n = 0 := by omega
    rw [O.local_iterate,hw]
    exact congrArg (p • ·) (single_eq (F:=F) w e).symm
  | succ n =>
    obtain ⟨a,w,hw⟩ := (hc s hs').2 n _ hdx
    let z := single (F:=F) ((j:ℤ)-1) (((-1):ℤ)^depth s • a)
    have ez : z.val n = (-1:ℤ)^depth s • a := single_eq _ (by omega)
    refine ⟨z,single (F:=F) (j:ℤ) w,fiber_ext ?_⟩
    intro k hk
    obtain rfl : k = n+1 := by omega
    rw [O.local_iterate,hw]
    change _ = (O.vert _ _ z).val (n+1) + p • (single (F:=F) (j:ℤ) w).val (n+1)
    rw [O.vert_succ _ (by omega),ez,map_zsmul,sign_sign,single_eq w e]

variable {V : Type} [AddCommGroup V] {D : V →+ V}

theorem divisible (h : O.Valid j) (P : Classes (band h) D) (hc : O.Cartan p)
    (ht : ∀ s n (x : (F n).M s), p • x = 0 → x = 0)
    (x : Term F j) (hx : O.diff j x = 0) :
    ∃ z, O.diff j z = 0 ∧ (diffPower D p)^[j+1] (P.π x) = p • P.π z := by
  refine (diagonal h).divisible (local_of_cartan h hc) P ?_ x hx
  intro s y hy
  exact Subtype.ext (funext fun n => ht s n (y.val n)
    (congrArg (fun t : Fiber F ((j:ℤ)+1) s => t.val n) hy))

end Operators

end
end BinomialPowerSums.Katz
