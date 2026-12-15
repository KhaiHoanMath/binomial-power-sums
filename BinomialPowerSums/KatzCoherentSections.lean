import BinomialPowerSums.KatzCoherentSums

/-!
# Extending local sections after twisting

The first common power clears denominators on all charts. The second
makes the representatives agree on every inclusion. Restrictions need
not be injective.
-/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {σ R : Type} [Fintype σ] [LinearOrder σ] [CommRing R]
variable {F G : Presheaf σ R} {s t : Finset σ} {a b : σ → ℤ} {i j : σ}


abbrev Patch (σ : Type) := {s : Finset σ // s.Nonempty}
abbrev Edge (σ : Type) := {p : Patch σ × Patch σ // p.1.val ⊆ p.2.val}

def vertex (s : Patch σ) : σ := s.prop.choose

omit [LinearOrder σ] [Fintype σ] in
theorem vertex_mem (s : Patch σ) : vertex s ∈ s.val := s.prop.choose_spec

def point (j : σ) : Patch σ := ⟨{j},singleton_nonempty _⟩

omit [LinearOrder σ] [Fintype σ] in
@[simp] theorem vertex_point (j : σ) : vertex (point j) = j :=
  mem_singleton.mp (vertex_mem (point j))

namespace Action
variable (A : Action F)

def Agrees (n : ℕ) (y : ∀ s : Patch σ, F.M s.val) : Prop :=
  ∀ (s t : Patch σ) (h : s.val ⊆ t.val),
    F.res h (y s) = A.act t.val (n • ratio (vertex s) (vertex t)) (y t)

/-- Comparison after inverting the extra coordinate. -/
def Lifts (j : σ) (x : F.M {j}) (n : ℕ) (y : ∀ s : Patch σ, F.M s.val) : Prop :=
  ∀ s : Patch σ, F.res (subset_insert j s.val) (y s) =
    A.act (insert j s.val) (n • ratio (vertex s) j)
      (F.res (singleton_subset_iff.mpr (mem_insert_self j s.val)) x)

variable {A} (hA : A.Coherent)

include hA in
theorem lifts_exist (j : σ) (x : F.M {j}) : ∃ n, ∃ y, A.Lifts j x n y := by
  classical
  let z (s : Patch σ) := F.res (singleton_subset_iff.mpr (mem_insert_self j s.val)) x
  obtain ⟨n,hn⟩ := uniform (fun s => hA.extend (vertex_mem s) j (z s)) fun s _ m =>
    A.extend_more (vertex_mem s) j (z s) m
  choose y hy using hn
  exact ⟨n,y,hy⟩

variable {x : F.M {j}} {n : ℕ} {y : ∀ s : Patch σ, F.M s.val}

theorem Lifts.at_point (h : A.Lifts j x n y) : y (point j) = x := by
  have he := h (point j)
  rw [vertex_point,ratio_self,smul_zero,A.one] at he
  have hh := congrArg (F.res (show insert j (point j).val ⊆ {j} by simp [point])) he
  rw [F.trans,F.trans] at hh
  exact (F.refl _).symm.trans (hh.trans (F.refl _))

theorem Lifts.defect (h : A.Lifts j x n y) (s t : Patch σ) (hst : s.val ⊆ t.val) :
    F.res (subset_insert j t.val) (F.res hst (y s) -
      A.act t.val (n • ratio (vertex s) (vertex t)) (y t)) = 0 := by
  let k := insert_subset_insert j hst
  have hs := vertex_mem s
  have ht := vertex_mem t
  have hi := subset_insert j t.val
  have eq : F.res hi (F.res hst (y s)) =
      F.res k (F.res (subset_insert j s.val) (y s)) := by rw [F.trans,F.trans]
  rw [map_sub,eq,h s,←A.nat ((admissible_ratio (mem_insert_of_mem hs) j).nsmul n),F.trans,
    ←A.nat ((admissible_ratio (hst hs) (vertex t)).nsmul n),h t,
    ←A.add ((admissible_ratio (hi (hst hs)) (vertex t)).nsmul n)
      ((admissible_ratio (hi ht) j).nsmul n),←smul_add,ratio_add,sub_self]

include hA in
theorem Lifts.uniform_defect (h : A.Lifts j x n y) :
    ∃ m : ℕ, ∀ (s t : Patch σ) (hst : s.val ⊆ t.val),
      A.act t.val (m • ratio (vertex s) j) (F.res hst (y s) -
        A.act t.val (n • ratio (vertex s) (vertex t)) (y t)) = 0 := by
  classical
  obtain ⟨m,hm⟩ := uniform (fun e : Edge σ =>
    hA.kill (e.prop (vertex_mem e.val.1)) j _ (h.defect e.val.1 e.val.2 e.prop))
    (fun e _ m => A.kill_more (e.prop (vertex_mem e.val.1)) j _ m)
  exact ⟨m,fun s t hst => hm ⟨(s,t),hst⟩⟩

include hA in
theorem extend_section (j : σ) (x : F.M {j}) :
    ∃ n, ∃ y : ∀ s : Patch σ, F.M s.val, A.Agrees n y ∧ y (point j) = x := by
  obtain ⟨n,y,hy⟩ := lifts_exist hA j x
  obtain ⟨m,hm⟩ := hy.uniform_defect hA
  refine ⟨m+n,fun s => A.act s.val (m • ratio (vertex s) j) (y s),?_,?_⟩
  · intro s t hst
    have ha := admissible_ratio (hst (vertex_mem s)) j
    have hb := admissible_ratio (hst (vertex_mem s)) (vertex t)
    have hc := admissible_ratio (vertex_mem t) j
    have he := hm s t hst
    rw [map_sub,sub_eq_zero,←A.add (ha.nsmul m) (hb.nsmul n)] at he
    rw [←A.nat ((admissible_ratio (vertex_mem s) j).nsmul m),he,
      ←A.add (hb.nsmul (m+n)) (hc.nsmul m),
      ←ratio_add (vertex s) (vertex t) j,smul_add,add_smul]
    congr 2
    abel
  · simp only [vertex_point,ratio_self,smul_zero,A.one]
    exact hy.at_point

end Action

end
end BinomialPowerSums.KatzCoherent
