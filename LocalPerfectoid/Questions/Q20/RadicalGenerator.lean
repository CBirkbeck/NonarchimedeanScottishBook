module
public import LocalPerfectoid.Questions.Q20.RadicalAny
public import LocalPerfectoid.Questions.Q20.RadicalAll

/-! # Arbitrary positive radical equations and their quotients -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

open Polynomial

variable {m p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B]

include hp
private theorem split_image_any {C' : Type} [CommRing C'] [Algebra A C']
    (hs : SwanSeminormal B) (hm : 0 < m)
    {a : A} (hC : SwanSeminormal C') (j : AdjoinRoot (X ^ m - C a) →ₐ[A] C')
    (hj : Subintegral j.toRingHom) (e : AdjoinRoot (X ^ m - C a) →ₐ[A] B) :
    Split (A := A) (e (AdjoinRoot.root (X ^ m - C a))) := by
  obtain ⟨g, hg⟩ := Subintegral.algebra_lift (e := j) hj hs e
  have hsplit := Radical.split_any (p := p) (j := j) hm hC hj (j (AdjoinRoot.root (X ^ m - C a)))
  rw [← hg]
  exact hsplit.map g

/-- A single positive power in A gives a solvable splitting equation, even when
the chosen root satisfies additional relations or the map to B has a kernel. -/
theorem split_of_power_any (hs : SwanSeminormal B)
    (hm : 0 < m) (b : B) {a : A} (hb : b ^ m = algebraMap A B a) :
    Split (A := A) b := by
  let R := AdjoinRoot (X ^ m - C a)
  let S := SwanObject.ring R
  let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h : aeval b (X ^ m - C a) = 0 := by rw [map_sub, map_pow, aeval_X, aeval_C, hb, sub_self]
  let e : R →ₐ[A] B := AdjoinRoot.liftAlgHom (X ^ m - C a) (Algebra.ofId A B) b h
  have ht : e (AdjoinRoot.root (X ^ m - C a)) = b :=
    AdjoinRoot.liftAlgHom_root (X ^ m - C a) (Algebra.ofId A B) b h
  rw [← ht]
  exact split_image_any (C' := ↥S) (a := a) (p := p) hs hm (SwanObject.swan R)
    (IsScalarTower.toAlgHom A R S) (SwanObject.subintegral R) e

end ScottishTwenty.Solvable
end
