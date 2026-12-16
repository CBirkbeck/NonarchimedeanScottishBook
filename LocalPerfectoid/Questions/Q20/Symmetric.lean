module
public import LocalPerfectoid.Questions.Q20.OrderOrbit
public import LocalPerfectoid.Questions.Q20.GroupSwan

/-! # Symmetric group splitting over a Swan-seminormal ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Polynomial Function

variable {A : Type} [CommRing A] (hs : SwanSeminormal A)
    (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)

include hs hf in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- A single seminormal algebra splits the equation, with symmetric
group acting on the labels and fixed ring exactly the given base. -/
theorem symmetric {F : A[X]} (hF : F.Monic) :
    let G := Equiv.Perm (Fin F.natDegree)
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra A P) (_ : Algebra.IsIntegral A P)
      (_ : MulSemiringAction G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G)
      (x : Fin F.natDegree → P),
      Injective (algebraMap A P) ∧ SwanSeminormal P ∧
      F.map (algebraMap A P) = (∏ i : Fin F.natDegree, ((X : P[X]) - C (x i))) ∧ ∀ s : G, ∀ i, s • x i = x (s i) := by
  intro G
  have := reduced_of_swan hs
  obtain ⟨D,_,_,hi,x,hx⟩ := split hF
  obtain ⟨R,_,_,_,y,u,hR,hy,ho,hm,hu,ht⟩ := orbit hF hi x hx
  let P := SwanObject.ring R
  let : Algebra A P := ((algebraMap R P).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R P := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral A P := Algebra.IsIntegral.trans R
  let j : R →ₐ[A] P := IsScalarTower.toAlgHom A R P
  have hP : SwanSeminormal P := SwanObject.swan R
  obtain ⟨hi',act,hc,hf',he⟩ := lift_action (S := ↥P) hs hf hP (j := j)
    (SwanObject.subintegral R) hR u ho hm ht
  refine ⟨P,inferInstance,inferInstance,inferInstance,act,hc,hf',fun i ↦ j (y i),hi',hP,?_,?_⟩
  · have hh := map_factor (S := ↥P) j.toRingHom hy
    rw [Polynomial.map_map,show j.toRingHom.comp (algebraMap A R) = algebraMap A P from
      RingHom.ext j.commutes] at hh
    exact hh
  · intro s i
    exact (he _ _).trans (congrArg j (hu s i))

end ScottishTwenty.Ordered
end
