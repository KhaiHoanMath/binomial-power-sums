import BinomialPowerSums.SeedDualSystem

/-! # Naturality of the concomitant under ring maps and specialization -/

namespace BinomialPowerSums.SeedDual

open TensorChains Module Finset PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries HahnSeries RatFunc Differential
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

attribute [local instance] constantsTower
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {r : ℕ} {F G : Type} [Field F] [Field G]

structure Compatible (R : F → G → Prop) : Prop where
  zero : R 0 0
  one : R 1 1
  sign : R (-1) (-1)
  add : ∀ x y u v, R x y → R u v → R (x+u) (y+v)
  mul : ∀ x y u v, R x y → R u v → R (x*u) (y*v)

namespace Compatible

variable {R : F → G → Prop} (h : Compatible R)
include h

theorem sub {x y u v} (a : R x y) (b : R u v) : R (x-u) (y-v) := by
  simpa [sub_eq_add_neg] using h.add _ _ _ _ a (h.mul _ _ _ _ h.sign b)

theorem pow (n : ℕ) : R ((-1)^n) ((-1)^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact h.one
  | succ n ih => rw [pow_succ,pow_succ]; exact h.mul _ _ _ _ ih h.sign

theorem sum {ι : Type} (s : Finset ι) {f : ι → F} {g : ι → G}
    (hf : ∀ i, R (f i) (g i)) : R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact h.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact h.add _ _ _ _ (hf i) ih

theorem bracket_rel {x y : Space F r} {u v : Space G r}
    (hx : ∀ i j, R (x i j) (u i j)) (hy : ∀ i j, R (y i j) (v i j)) :
    R (bracket x y) (bracket u v) :=
  h.sum univ fun i => h.sum univ fun j => h.mul _ _ _ _
    (h.mul _ _ _ _ (h.mul _ _ _ _ (h.pow _) (h.pow _)) (hx i j)) (hy _ _)

theorem lower_rel {x : Space F r} {y : Space G r}
    (hx : ∀ i j, R (x i j) (y i j)) (i j : Fin r) :
    R (lower F r x i j) (lower G r y i j) := by
  rw [lower_apply,lower_apply]
  apply h.add
  · split
    · apply hx
    · exact h.zero
  · split
    · apply hx
    · exact h.zero

theorem correction_rel {D : ℕ → Space F r} {H : ℕ → Space G r}
    (hd : ∀ k i j, R (D k i j) (H k i j)) (n) (i j : Fin r) :
    R (correction D n i j) (correction H n i j) := by
  induction n generalizing i j with
  | zero => simpa [correction] using h.zero
  | succ n ih =>
    rw [correction_step,correction_step,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    exact h.add _ _ _ _ (hd _ _ _) (h.lower_rel ih i j)

theorem pair_rel {x : Space F r} {y : Space G r} {Z D : ℕ → Space F r} {Y H : ℕ → Space G r}
    (hx : ∀ i j, R (x i j) (y i j))
    (hz : ∀ k i j, R (Z k i j) (Y k i j))
    (hd : ∀ k i j, R (D k i j) (H k i j)) :
    R (pair x Z D) (pair y Y H) :=
  h.sub (h.bracket_rel (hz 0) hx)
    (h.sum (range r) fun i => h.mul _ _ _ _ (h.pow _) (h.bracket_rel (hz i) (hd _)))

end Compatible

theorem atCompatible : Compatible At where
  zero := ⟨0,(map_zero _).symm,map_zero _⟩
  one := ⟨1,(map_one _).symm,map_one _⟩
  sign := ⟨-1,by simp,by simp⟩
  add x y u v h k := by
    obtain ⟨a,rfl,rfl⟩ := h
    obtain ⟨b,rfl,rfl⟩ := k
    exact ⟨a+b,(map_add _ _ _).symm,map_add _ _ _⟩
  mul x y u v h k := by
    obtain ⟨a,rfl,rfl⟩ := h
    obtain ⟨b,rfl,rfl⟩ := k
    exact ⟨a*b,(map_mul _ _ _).symm,map_mul _ _ _⟩

theorem At.ne {x c} (h : At x c) (hc : c ≠ 0) : x ≠ 0 := by
  obtain ⟨a,rfl,rfl⟩ := h
  intro he
  rw [(map_eq_zero_iff _ emb_injective).mp he,map_zero] at hc
  exact hc rfl

variable [NeZero r] [Algebra K F] [Algebra K G]

def raw (a : ℂ) (U : ℕ → Space ℂ r) (φ ψ : L →ₗ[K] F) : F :=
  pair (value ψ (moments a r)) (fun n => value φ (restore a U n)) (fun n => value ψ (flux a r n))

theorem raw_rel (a : ℂ) (hr : 2 ≤ r) (U : ℕ → Space ℂ r)
    (hu : ∀ f, pairing U f ∈ spanW a r) {R : F → G → Prop} (h : Compatible R)
    (φ ψ : L →ₗ[K] F) (φ' ψ' : L →ₗ[K] G)
    (hp : ∀ x ∈ spanW a r, R (φ x) (φ' x))
    (hq : ∀ x ∈ spanW a r, R (ψ x) (ψ' x)) :
    R (raw a U φ ψ) (raw a U φ' ψ') :=
  h.pair_rel (fun i j => hq _ (moments_mem a hr (coord i j)))
    (fun k i j => hp _ (restore_mem a hr U hu k (coord i j)))
    (fun k i j => hq _ (flux_mem a hr k (coord i j)))

omit [NeZero r] in
theorem value_add (U : ℕ → Space ℂ r) (φ ψ : L →ₗ[K] F) :
    value (φ+ψ) U = value φ U + value ψ U := rfl

omit [NeZero r] in
theorem value_smul (U : ℕ → Space ℂ r) (φ : L →ₗ[K] F) (c : F) :
    value (c • φ) U = c • value φ U := rfl

def form (a : ℂ) (U : ℕ → Space ℂ r) (F : Type) [Field F] [Algebra K F] :
    LinearMap.BilinForm F (L →ₗ[K] F) where
  toFun φ :=
    { toFun := raw a U φ
      map_add' ψ χ := by
        simp only [raw,pair,term,value_add,bracket_add',mul_add,sum_add_distrib]
        abel
      map_smul' c ψ := by
        simp only [raw,pair,term,value_smul,bracket_smul',RingHom.id_apply,smul_eq_mul,
          mul_sub,mul_sum,mul_left_comm c] }
  map_add' φ ψ := by
    ext χ
    change raw a U (φ+ψ) χ = raw a U φ χ + raw a U ψ χ
    simp only [raw,pair,term,value_add,bracket_add,mul_add,sum_add_distrib]
    abel
  map_smul' c φ := by
    ext χ
    change raw a U (c • φ) χ = c * raw a U φ χ
    simp only [raw,pair,term,value_smul,bracket_smul,mul_sub,mul_sum,mul_left_comm c]

end
end BinomialPowerSums.SeedDual
