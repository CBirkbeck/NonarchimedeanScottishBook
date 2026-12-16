module
public import LocalPerfectoid.Questions.Q20.Wreath
public import LocalPerfectoid.Questions.Q20.TowerCover

/-! # Composition of two perfectoid solvable covers -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial


variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

namespace TowerCover

set_option maxHeartbeats 1200000 in
/-- The top ring is mapped to a perfectoid solvable cover of the
original base. The scalar structures agree under the tower maps. -/
theorem compose (D : TowerCover p A) (E : TowerCover p D.R) :
    ∃ (P : TowerCover p A) (g : D.R →ₐ[A] P.R) (k : E.R →+* P.R),
      k.comp (algebraMap D.R E.R) = g.toRingHom := by
  let _ : Algebra A E.R := ((algebraMap D.R E.R).comp (algebraMap A D.R)).toAlgebra
  have : IsScalarTower A D.R E.R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsReduced D.R := IsPerfectoidTateRing.isReduced p
  obtain ⟨R,_,_,_,_,_,hi,⟨j⟩⟩ := wreath D.G E.G (Laurent.perfectoid_swan (p := p))
    (Descent.perfect_residue p) D.inj E.inj
  let _ := Fintype.ofFinite (E.G ≀ᵣ D.G)
  have := Wreath.solvable D.G E.G
  obtain ⟨P,⟨u⟩⟩ := receive (p := p) (E.G ≀ᵣ D.G) hi
  exact ⟨P,(u.comp j).comp (IsScalarTower.toAlgHom A D.R E.R),(u.comp j).toRingHom,rfl⟩

end TowerCover
end ScottishTwenty.Solvable
end
