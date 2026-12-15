import BinomialPowerSums.KatzCoherentSquare

/-! # Maps and kernels of patch diagrams -/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {σ R : Type} [CommRing R]

namespace Presheaf

structure Hom (F G : Presheaf σ R) where
  app : ∀ s, F.M s →ₗ[R] G.M s
  natural : ∀ {s t} (h : s ⊆ t) (x : F.M s), app t (F.res h x) = G.res h (app s x)

variable {F G : Presheaf σ R}

/-- Pointwise product, used to form finite sums of twists. -/
def prod {I : Type} (A : I → Presheaf σ R) : Presheaf σ R where
  M s := ∀ i, (A i).M s
  res h := LinearMap.pi fun i => ((A i).res h).comp (LinearMap.proj i)
  trans h k x := funext fun i => (A i).trans h k (x i)
  refl x := funext fun i => (A i).refl (x i)

def proj {I : Type} (A : I → Presheaf σ R) (i : I) : Hom (prod A) (A i) where
  app _ := LinearMap.proj i
  natural _ _ := rfl

namespace Hom
variable (f : Hom F G)

def chain (q : ℕ) : F.C q →ₗ[R] G.C q :=
  LinearMap.pi fun s => (f.app s.val).comp (LinearMap.proj s)

theorem chain_apply (q : ℕ) (x : F.C q) (s : Face σ q) :
    f.chain q x s = f.app s.val (x s) := rfl

theorem commute [LinearOrder σ] (q : ℕ) (x : F.C q) :
    f.chain (q+1) (F.d q x) = G.d q (f.chain q x) := by
  funext s
  simp only [chain_apply,d_apply,map_sum,map_zsmul,f.natural]
  rfl

def ker : Presheaf σ R where
  M s := LinearMap.ker (f.app s)
  res := fun {s t} h => ((F.res h).comp (LinearMap.ker (f.app s)).subtype).codRestrict
    (LinearMap.ker (f.app t)) fun x => by
      change f.app t (F.res h x.val) = 0
      rw [f.natural,show f.app s x.val = 0 from x.prop,map_zero]
  trans h k x := Subtype.ext (F.trans h k x.val)
  refl x := Subtype.ext (F.refl x.val)

def incl : Hom f.ker F where
  app s := (LinearMap.ker (f.app s)).subtype
  natural _ _ := rfl

theorem injective (q : ℕ) : Function.Injective (f.incl.chain q) := by
  intro x y h
  exact funext fun s => Subtype.ext (congrFun h s)

theorem exact (q : ℕ) (x : F.C q) : f.chain q x = 0 ↔
    ∃ y, f.incl.chain q y = x := by
  constructor
  · intro h
    exact ⟨fun s => ⟨x s,congrFun h s⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact funext fun s => (y s).prop

theorem surjective (h : ∀ s, Function.Surjective (f.app s)) (q : ℕ) :
    Function.Surjective (f.chain q) := by
  intro x
  choose y hy using fun s : Face σ q => h s.val (x s)
  exact ⟨y,funext hy⟩

end Hom
end Presheaf

end
end BinomialPowerSums.KatzCoherent
