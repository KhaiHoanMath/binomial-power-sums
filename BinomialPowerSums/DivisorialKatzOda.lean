import BinomialPowerSums.CanonicalDzDifferential
import BinomialPowerSums.DivisorialLogSheaf

/-! # Katz–Oda maps preserve the intrinsic pole weights

Projection from absolute to relative forms is onto on every pole weight.
Insertion of the parameter differential goes in the other direction and
preserves that same weight. Both assertions hold for any map of algebras,
before choosing a smooth chart or a lift of the parameter derivation.
-/

namespace BinomialPowerSums.DivisorialLog
open KaehlerDifferential LogBoundary ParameterCotangent
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
variable {A S I : Type} [CommRing A] [CommRing S] [Algebra K A] [Algebra ℚ A]
  [Algebra K S] [Algebra ℚ S] [IsScalarTower ℚ K S]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

section Chart

variable [Algebra A S] [IsScalarTower K A S] [IsScalarTower ℚ A S] (u : I → Sˣ)
private abbrev π₁ (A S : Type) [CommRing A] [CommRing S] [Algebra K S] [Algebra ℚ S]
    [IsScalarTower ℚ K S] [Algebra A S] :=
  (KaehlerDifferential.map ℚ K S S).restrictScalars A

private theorem projection_regularOne :
    (regularOne («K»:=ℚ) (S:=S) (A:=A)).map (π₁ A S) = regularOne («K»:=K) := by
  rw [regularOne, Submodule.map_span, ← Set.range_comp, regularOne]
  congr 2
  funext a
  exact map_D ℚ K S S (algebraMap A S a)

private theorem projection_logOne :
    (logOne («K»:=ℚ) (A:=A) u).map (π₁ A S) = logOne («K»:=K) u := by
  rw [logOne, Submodule.map_sup, projection_regularOne, Submodule.map_span,
    ← Set.range_comp, logOne]
  congr 3
  funext i
  change KaehlerDifferential.map ℚ K S S (dlog (u i)) = _
  rw [dlog, map_smul, map_D, Algebra.algebraMap_self_apply]
  rfl

private theorem projection_weight (n w : ℕ) :
    (weight («K»:=ℚ) (A:=A) u n w).map ((projection (S:=S) n).restrictScalars A) =
      weight («K»:=K) (A:=A) u n w := by
  classical
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
    change projection n (exteriorPower.ιMulti S n a) ∈ weight («K»:=K) (A:=A) u n w
    rw [projection, exteriorPower.map_apply_ιMulti]
    apply Submodule.subset_span
    refine ⟨_,J,hJ,?_,?_,rfl⟩
    · intro i hi
      rw [← projection_logOne]
      exact ⟨a i, hl i hi, rfl⟩
    · intro i hi
      rw [← projection_regularOne]
      exact ⟨a i, hr i hi, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
    have h (i : Fin n) : ∃ b : Ω[S⁄ℚ], (i ∈ J → b ∈ logOne (A:=A) u) ∧
        (i ∉ J → b ∈ regularOne (A:=A)) ∧ π₁ A S b = a i := by
      by_cases hi : i ∈ J
      · obtain ⟨b,hb,he⟩ := Submodule.mem_map.mp
          ((projection_logOne (A:=A) u) ▸ hl i hi :
            a i ∈ (logOne («K»:=ℚ) (A:=A) u).map (π₁ A S))
        exact ⟨b, fun _ => hb, fun e => False.elim (e hi), he⟩
      · obtain ⟨b,hb,he⟩ := Submodule.mem_map.mp
          ((projection_regularOne (A:=A) (S:=S)) ▸ hr i hi :
            a i ∈ (regularOne («K»:=ℚ) (A:=A)).map (π₁ A S))
        exact ⟨b, fun e => False.elim (hi e), fun _ => hb, he⟩
    choose b hb using h
    refine ⟨exteriorPower.ιMulti S n b,
      Submodule.subset_span ⟨b,J,hJ,fun i => (hb i).1,fun i => (hb i).2.1,rfl⟩,?_⟩
    change projection n (exteriorPower.ιMulti S n b) = _
    rw [projection, exteriorPower.map_apply_ιMulti]
    exact congrArg (exteriorPower.ιMulti S n) (funext fun i => (hb i).2.2)


private theorem wedge_projection_weight (n w : ℕ) {x : ⋀[S]^n Ω[S⁄ℚ]}
    (hx : x ∈ weight (A:=A) u n w) :
    canonicalWedgeDz n (projection n x) ∈ weight («K»:=ℚ) (A:=A) u (n+1) w := by
  let L := ((canonicalWedgeDz n).comp (projection (S:=S) n)).restrictScalars A
  suffices weight («K»:=ℚ) (A:=A) u n w ≤ (weight («K»:=ℚ) (A:=A) u (n+1) w).comap L from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
  change canonicalWedgeDz n (projection n (exteriorPower.ιMulti S n a)) ∈ weight («K»:=ℚ) (A:=A) u (n+1) w
  rw [projection, exteriorPower.map_apply_ιMulti, canonicalWedgeDz_generator]
  apply Submodule.subset_span
  refine ⟨_, J.map (Fin.succEmb n), (Finset.card_map _).trans_le hJ, ?_, ?_, rfl⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact hl i hi
  · intro j hj
    induction j using Fin.cases with
    | zero =>
      apply Submodule.subset_span
      exact ⟨algebraMap K A RatFunc.X, congrArg (D ℚ S)
        (IsScalarTower.algebraMap_apply K A S RatFunc.X).symm⟩
    | succ i => exact hr i (fun hi => hj (Finset.mem_map.mpr ⟨i,hi,rfl⟩))

end Chart

variable (f : A →ₐ[K] S) (n w : ℕ)

theorem projection_ringWeight {x : ⋀[S]^n Ω[S⁄ℚ]} (hx : x ∈ ringWeight (f.restrictScalars ℚ) n w) :
    projection n x ∈ ringWeight f n w := by
  let : Algebra A S := f.toRingHom.toAlgebra
  let : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let : IsScalarTower ℚ A S := IsScalarTower.of_algebraMap_eq fun c =>
    ((f.restrictScalars ℚ).commutes c).symm
  let v := fun c : {c : A // IsUnit (f c)} => c.property.unit
  change projection n x ∈ weight («K»:=K) (A:=A) v n w
  rw [← projection_weight]
  exact ⟨x,hx,rfl⟩

theorem projection_ringWeight_surjective {x : ⋀[S]^n Ω[S⁄K]} (hx : x ∈ ringWeight f n w) :
    ∃ y ∈ ringWeight (f.restrictScalars ℚ) n w, projection n y = x := by
  let : Algebra A S := f.toRingHom.toAlgebra
  let : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let : IsScalarTower ℚ A S := IsScalarTower.of_algebraMap_eq fun c =>
    ((f.restrictScalars ℚ).commutes c).symm
  let v := fun c : {c : A // IsUnit (f c)} => c.property.unit
  have h : x ∈ weight («K»:=K) (A:=A) v n w := hx
  rw [← projection_weight] at h
  exact Submodule.mem_map.mp h

theorem canonicalWedgeDz_ringWeight {x : ⋀[S]^n Ω[S⁄K]} (hx : x ∈ ringWeight f n w) :
    canonicalWedgeDz n x ∈ ringWeight (f.restrictScalars ℚ) (n+1) w := by
  obtain ⟨y,hy,rfl⟩ := projection_ringWeight_surjective f n w hx
  let : Algebra A S := f.toRingHom.toAlgebra
  let : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let : IsScalarTower ℚ A S := IsScalarTower.of_algebraMap_eq fun c =>
    ((f.restrictScalars ℚ).commutes c).symm
  let v := fun c : {c : A // IsUnit (f c)} => c.property.unit
  exact wedge_projection_weight (A:=A) v n w hy

end
end BinomialPowerSums.DivisorialLog
