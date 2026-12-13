import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.Maps

/-!
# Surjective endomorphisms of Noetherian rings

The ascending chain of kernels of the iterates stabilizes. Surjectivity
then forces the first kernel to vanish. This ring statement does not
require the endomorphism to be linear over the ring itself.
-/

namespace BinomialPowerSums.NoetherianRing

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- A surjective endomorphism of a Noetherian ring is injective. -/
theorem injective_of_surjective (f : R →+* R) (hf : Function.Surjective f) :
    Function.Injective f := by
  have hmono : Monotone (fun n : ℕ => RingHom.ker (f^n)) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change f^[n+1] x = 0
    rw [Function.iterate_succ_apply']
    change f^[n] x = 0 at hx
    rw [hx,map_zero]
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) ⟨_,hmono⟩
  change ∀ m, n ≤ m → RingHom.ker (f^n) = RingHom.ker (f^m) at hn
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨y,hy⟩ := hf.iterate n x
  have hyker : y ∈ RingHom.ker (f^(n+1)) := by
    change f^[n+1] y = 0
    rw [Function.iterate_succ_apply',hy]
    exact hx
  have hny : f^[n] y = 0 := by
    change y ∈ RingHom.ker (f^n)
    rw [hn (n+1) (Nat.le_succ n)]
    exact hyker
  change x = 0
  exact hy.symm.trans hny

/-- Mutual surjections between Noetherian rings are isomorphisms on
underlying sets. This is useful after constructing solution-ring
comparisons by constant specialization. -/
theorem injective_of_mutual_surjections {S : Type*} [CommRing S]
    (f : R →+* S) (g : S →+* R)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Injective f :=
  Function.Injective.of_comp
    (injective_of_surjective (g.comp f) (hg.comp hf))

end BinomialPowerSums.NoetherianRing
