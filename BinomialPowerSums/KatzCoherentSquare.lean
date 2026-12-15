import BinomialPowerSums.KatzCoherentBasic

/-! # The ordered Čech differential squares to zero -/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {σ R : Type} [CommRing R] [LinearOrder σ]

namespace Presheaf
variable (F : Presheaf σ R)

private abbrev Pairs (s : Finset σ) := (i : s) × ↥(s.erase i.val)

private def swap (s : Finset σ) (z : Pairs s) : Pairs s :=
  ⟨⟨z.2.val,(mem_erase.mp z.2.prop).2⟩,
    ⟨z.1.val,mem_erase.mpr ⟨(mem_erase.mp z.2.prop).1.symm,z.1.prop⟩⟩⟩

omit [LinearOrder σ] in
private theorem res_eq {n : ℕ} (x : F.C n) {s : Finset σ} (a b : Face σ n)
    (ha : a.val ⊆ s) (hb : b.val ⊆ s) (he : a.val = b.val) :
    F.res ha (x a) = F.res hb (x b) := by
  obtain rfl := Subtype.ext he
  rfl

theorem square (n : ℕ) (x : F.C n) : F.d (n+1) (F.d n x) = 0 := by
  funext s
  rw [d_apply,Pi.zero_apply]
  simp only [d_apply,map_sum,smul_sum,map_zsmul,← mul_smul]
  rw [sum_sigma']
  refine sum_ninvolution (swap s.val) ?_ ?_ ?_ ?_
  · intro z
    let i := z.1
    let j := z.2
    have hj : j.val ∈ s.val := (mem_erase.mp j.prop).2
    have hne : i.val ≠ j.val := (mem_erase.mp j.prop).1.symm
    dsimp only [face,swap]
    rw [sign_erase _ i.prop hj hne,neg_smul,neg_add_eq_zero]
    rw [F.trans,F.trans]
    congr 1
    exact F.res_eq x (s:=s.val)
      (face (face s i.val i.prop) j.val j.prop)
      (face (face s j.val hj) i.val (mem_erase.mpr ⟨hne,i.prop⟩))
      _ _ erase_right_comm
  · intro z _ he
    exact (mem_erase.mp z.2.prop).1 (congrArg (fun a : Pairs s.val => a.1.val) he)
  · intro z
    exact mem_sigma.mpr ⟨mem_attach _ _,mem_attach _ _⟩
  · intro z
    rfl

end Presheaf

end
end BinomialPowerSums.KatzCoherent
