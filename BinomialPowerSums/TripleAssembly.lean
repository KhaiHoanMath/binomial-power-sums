import BinomialPowerSums.QuarticJetConnection
import BinomialPowerSums.QuarticJetField
import BinomialPowerSums.SharedPrimeIndependence

/-! # Reordering the primitive and the quartic coordinates

First leave the last cubic companion out and adjoin the quartic
coordinates over the cubic primitive. Then move the primitive past
those coordinates, so that its partial derivative fixes all the
quartic data. This is where the independence of the two extensions
enters the proof.
-/

namespace BinomialPowerSums.QuarticJet.Assembly
open PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
variable {y dy z dz r u : L}

theorem split (hi : AlgebraicIndependent K ![y,dy,z,dz,r,f,laurentD f]) :
    AlgebraicIndependent K ![y,dy,z,dz,r] ∧
    AlgebraicIndependent (field (insert r {y,dy,z,dz})) ![f,t] := by
  constructor
  · let e : Fin 5 → Fin 7 := ![0,1,2,3,4]
    have he : Function.Injective e := by decide
    convert! hi.comp e he using 1
    funext i
    fin_cases i <;> rfl
  · apply SharedPrime.pair
    · apply IntermediateField.transcendental_adjoin_iff.mpr
      have hf := hi.transcendental_adjoin (i := 5) (s := {4,0,1,2,3}) (by decide)
      rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton] at hf
      exact hf
    · apply over_adjoin
      rw [Set.union_singleton]
      apply IntermediateField.transcendental_adjoin_iff.mpr
      have ht := hi.transcendental_adjoin (i := 6) (s := {5,4,0,1,2,3}) (by decide)
      rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton] at ht
      let E := field (insert f (insert r {y,dy,z,dz}))
      have hd : Transcendental E (laurentD f) := IntermediateField.transcendental_adjoin_iff.mpr ht
      suffices Transcendental E t from IntermediateField.transcendental_adjoin_iff.mp this
      have hf : IsAlgebraic E f := isAlgebraic_algebraMap (A := L)
        (⟨f,IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩ : E)
      have hx : IsAlgebraic E x := by
        rw [← inc_Xr]
        exact isAlgebraic_algebraMap (A := L) (⟨_,E.algebraMap_mem Xr⟩ : E)
      intro ha
      apply hd
      have he : x * laurentD f = t*f := δ_f
      have he' := hx.inv.mul (ha.mul hf)
      rw [← he,inv_mul_cancel_left₀ x_ne] at he'
      exact he'

theorem combine (hi : AlgebraicIndependent K ![y,dy,z,dz,r])
    (hg : AlgebraicIndependent (field (insert r {y,dy,z,dz})) ![f,t,j,v,h]) :
    AlgebraicIndependent K ![y,dy,z,dz,r,f,t,j,v,h] := by
  let B := field (insert r {y,dy,z,dz})
  have hm (i : Fin 5) : ![y,dy,z,dz,r] i ∈ B := by
    apply IntermediateField.subset_adjoin
    fin_cases i <;> simp
  have hh := hi.sumElim_of_tower (S := B) (by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,hm i⟩,rfl⟩) hg
  let e : Fin 10 → Fin 5 ⊕ Fin 5 :=
    ![.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inl 0,.inl 1,.inl 2,.inl 3,.inl 4]
  have he : Function.Injective e := by decide
  convert! hh.comp e he using 1
  funext i
  fin_cases i <;> rfl

def rest (y dy z dz : L) : Set L := {y,dy,z,dz,f,t,j,v,h}

theorem pivot (hi : AlgebraicIndependent K ![y,dy,z,dz,r,f,t,j,v,h]) :
    Transcendental (field (rest y dy z dz)) r := by
  apply IntermediateField.transcendental_adjoin_iff.mpr
  have hr := hi.transcendental_adjoin (i := 4) (s := {0,1,2,3,5,6,7,8,9}) (by decide)
  rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton] at hr
  exact hr

theorem finish (hi : AlgebraicIndependent K ![y,dy,z,dz,r,f,t,j,v,h])
    (hu : Transcendental (field (insert r (rest y dy z dz))) u) :
    AlgebraicIndependent K ![y,dy,z,dz,r,f,t,j,v,h,u] := by
  let B := field (insert r (rest y dy z dz))
  have hm (i : Fin 10) : ![y,dy,z,dz,r,f,t,j,v,h] i ∈ B := by
    apply IntermediateField.subset_adjoin
    fin_cases i <;> simp [rest]
  have hh := hi.sumElim_of_tower (S := B) (by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,hm i⟩,rfl⟩) (y := fun _ : Unit ↦ u)
    (algebraicIndependent_unique_type_iff.mpr hu)
  let e : Fin 11 → Unit ⊕ Fin 10 :=
    ![.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl ()]
  have he : Function.Injective e := by decide
  convert! hh.comp e he using 1
  funext i
  fin_cases i <;> rfl

end
end BinomialPowerSums.QuarticJet.Assembly
