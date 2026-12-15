import BinomialPowerSums.SeedDualSpan

/-! # Regularity of the Euler derivatives of the clipped moments -/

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


local notation "t" => (emb PowerSeries.X)

def At (x : L) (c : ℂ) := ∃ a : ℂ⟦X⟧, x = emb a ∧ PowerSeries.constantCoeff a = c

def Reg (x : L) := ∃ a : ℂ⟦X⟧, x = emb a

theorem reg_mul {x y : L} (hx : Reg x) (hy : Reg y) : Reg (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,(map_mul _ _ _).symm⟩

theorem reg_pow (n : ℕ) : Reg (t^n) := ⟨_,(map_pow _ _ _).symm⟩

theorem reg_add {x y : L} (hx : Reg x) (hy : Reg y) : Reg (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,(map_add _ _ _).symm⟩

theorem regular_solve [FiniteDimensional ℂ V] (F : V →ₗ[ℂ] L)
    (A : V → V) (h : ∀ v, Reg (F v - t * F (A v))) (v : V) : Reg (F v) := by
  classical
  let b := Module.finBasis ℂ V
  have hclears (i) : ∃ n : ℕ, Reg (t ^ n * F (b i)) := by
    obtain ⟨⟨g, _, m, rfl⟩, hg⟩ := IsLocalization.surj
      (Submonoid.powers (PowerSeries.X : ℂ⟦X⟧)) (F (b i))
    change F (b i) * emb (PowerSeries.X ^ m) = emb g at hg
    exact ⟨m,g,by rw [mul_comm, ← map_pow,hg]⟩
  choose n hn using hclears
  let m := univ.sup n
  have hc (w : V) : Reg (t^m * F w) := by
    rw [← b.sum_repr w,map_sum,mul_sum]
    suffices hz : ∀ (s : Finset _), Reg (∑ i ∈ s, t ^ m * F (b.repr w i • b i)) from hz _
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i s hi ih =>
      rw [sum_insert hi]
      apply reg_add _ ih
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n i ≤ m from le_sup (f := n) (mem_univ i))
      rw [map_smul,← HahnSeries.C_mul_eq_smul,← LaurentSeries.algebraMap_apply,
        ← emb_C,hk,pow_add]
      rw [show t ^ n i * t ^ k * (emb (PowerSeries.C (b.repr w i)) * F (b i)) =
        t ^ k * (emb (PowerSeries.C (b.repr w i)) * (t ^ n i * F (b i))) by ring]
      exact reg_mul (reg_pow _) (reg_mul ⟨_,rfl⟩ (hn i))
  clear_value m
  induction m generalizing v with
  | zero => simpa using hc v
  | succ m ih =>
    apply ih v
    intro w
    convert reg_add (reg_mul (reg_pow m) (h w)) (hc (A w)) using 1
    ring

def eulerD : L →ₗ[ℂ] L where
  toFun x := t * laurentD x
  map_add' x y := by rw [map_add,mul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← HahnSeries.C_mul_eq_smul, ← LaurentSeries.algebraMap_apply,
      ← emb_C,laurentD.leibniz,deriv_emb,PowerSeries.derivative_C,map_zero,
      ← HahnSeries.C_mul_eq_smul,← LaurentSeries.algebraMap_apply,← emb_C]
    simp only [smul_eq_mul]
    ring

theorem t_smul (v : L) : t * v = (RatFunc.X : K) • v := by
  rw [Algebra.smul_def,RatFunc.coe_X,emb_X]

theorem eulerD_X (v : L) : eulerD (t * v) = t * v + t * eulerD v := by
  change t * laurentD (t*v) = t*v + t*(t * laurentD v)
  rw [laurentD.leibniz,deriv_emb,PowerSeries.derivative_X,map_one]
  simp only [smul_eq_mul]
  ring

def Eul (n : ℕ) : L →ₗ[ℂ] L := eulerD ^ n

theorem Eul_succ (n : ℕ) (v : L) : Eul (n+1) v = Eul n (eulerD v) := by
  rw [Eul,Eul,pow_succ,End.mul_apply]

theorem divided (φ : L →ₗ[K] L) (n : ℕ) (v : L)
    (h : ∀ k, k < n → Reg (φ (Eul k v))) :
    ∃ y, Reg y ∧ φ (Eul n (t * v)) = t * φ (Eul n v) + t * y := by
  induction n generalizing v with
  | zero =>
    refine ⟨0,⟨0,(map_zero _).symm⟩,?_⟩
    change φ (t*v) = t*φ v + t*0
    rw [t_smul,map_smul,t_smul,mul_zero,add_zero]
  | succ n ih =>
    obtain ⟨y,hy,ey⟩ := ih v (fun k hk => h k (by omega))
    obtain ⟨z,hz,ez⟩ := ih (eulerD v) (fun k hk => by
      rw [← Eul_succ]; exact h _ (by omega))
    refine ⟨φ (Eul n v) + y + z,reg_add (reg_add (h n (by omega)) hy) hz,?_⟩
    rw [Eul_succ,Eul_succ,eulerD_X,map_add,map_add,ey,ez]
    ring

theorem shifted (φ : L →ₗ[K] L) (n : ℕ) (v : L)
    (h : ∀ k, k ≤ n → Reg (φ (Eul k v))) : At (φ (Eul n (t * v))) 0 := by
  obtain ⟨y,hy,ey⟩ := divided φ n v (fun k hk => h k hk.le)
  obtain ⟨a,ha⟩ := reg_add (h n le_rfl) hy
  rw [ey,← mul_add,ha,← map_mul]
  exact ⟨_,rfl,by simp⟩

theorem regular_derivatives [FiniteDimensional ℂ V]
    (φ : L →ₗ[K] L) (W U : V →ₗ[ℂ] L) (T A D : V → V)
    (hw : ∀ f, Reg (φ (W f)))
    (ht : ∀ f, W f = U f - t * U (T f))
    (hd : ∀ f, eulerD (W f) = W (A f) + t * U (D f))
    (n : ℕ) : (∀ f, Reg (φ (Eul n (W f)))) ∧ ∀ f, Reg (φ (Eul n (U f))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hW (f) : Reg (φ (Eul n (W f))) := by
      cases n with
      | zero => exact hw _
      | succ m =>
        rw [Eul_succ,hd,map_add,map_add]
        obtain ⟨a,ha,_⟩ := shifted φ m (U (D f)) (fun k hk => (ih k (by omega)).2 _)
        exact reg_add ((ih m (by omega)).1 _) ⟨a,ha⟩
    refine ⟨hW, fun f => regular_solve ((φ.restrictScalars ℂ).comp ((Eul n).comp U)) T ?_ f⟩
    intro g
    change Reg (φ (Eul n (U g)) - t * φ (Eul n (U (T g))))
    obtain ⟨y,hy,ey⟩ := divided φ n (U (T g)) (fun k hk => (ih k hk).2 _)
    have he := hW g
    rw [ht,map_sub,map_sub,ey] at he
    convert reg_add he (reg_mul (show Reg t from ⟨_,rfl⟩) hy) using 1
    ring

end
end BinomialPowerSums.SeedDual
