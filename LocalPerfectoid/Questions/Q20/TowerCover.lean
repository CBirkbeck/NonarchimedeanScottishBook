module
public import LocalPerfectoid.Questions.Q20.TargetAny
public import LocalPerfectoid.Questions.Q20.ProductSwan

/-! # Simultaneous perfectoid splitting covers -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

/-- All auxiliary rings here are actual invariant perfectoid rings.
The chosen maps of auxiliary algebras will be algebraic. -/
structure TowerCover (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] where
  R : Type
  G : Type
  [ring : CommRing R]
  [uniform : UniformSpace R]
  [add : IsUniformAddGroup R]
  [top : IsTopologicalRing R]
  [tate : IsTateRing R]
  [complete : CompleteSpace R]
  [sep : T2Space R]
  [perfectoid : IsPerfectoidTateRing p R]
  [alg : Algebra A R]
  [grp : Group G]
  [finite : Fintype G]
  [solvable : Group.IsSolvable G]
  [action : MulSemiringAction G R]
  [comm : SMulCommClass G A R]
  [inv : Algebra.IsInvariant A R G]
  inj : Injective (algebraMap A R)

namespace TowerCover
attribute [instance] ring uniform add top tate complete sep perfectoid alg grp finite solvable
  action comm inv

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

theorem receive (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
    {D : Type} [CommRing D] [Algebra A D] [MulSemiringAction G D]
    [SMulCommClass G A D] [Algebra.IsInvariant A D G] (hi : Injective (algebraMap A D)) :
    ∃ E : TowerCover p A, Nonempty (D →ₐ[A] E.R) := by
  have := Algebra.IsInvariant.isIntegral A D G
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, he, h⟩ := target_any (p := p) G hi
  exact ⟨{ R := P, G := G, inj := he.injective }, h⟩

theorem pair (C D : TowerCover p A) :
    ∃ E : TowerCover p A, Nonempty (C.R →ₐ[A] E.R) ∧ Nonempty (D.R →ₐ[A] E.R) := by
  obtain ⟨S, _, _, _, _, _, _, _, _, _, _, _, _, hi, _, _, ⟨i⟩⟩ :=
    Vertical.base_change D.G C.G (Laurent.perfectoid_swan (p := p))
      (Laurent.perfectoid_swan (p := p)) (Descent.perfect_residue p) (Descent.perfect_residue p)
      C.inj D.inj
  obtain ⟨E, ⟨j⟩⟩ := receive (p := p) (D.G × C.G) hi
  exact ⟨E, ⟨j.comp i⟩, ⟨j.comp (IsScalarTower.toAlgHom A D.R S)⟩⟩

theorem collect {I : Type} [Finite I] (D : I → TowerCover p A) :
    ∃ E : TowerCover p A, ∀ i, Nonempty ((D i).R →ₐ[A] E.R) := by
  classical
  let := Fintype.ofFinite I
  have h (s : Finset I) : ∃ E : TowerCover p A, ∀ i ∈ s, Nonempty ((D i).R →ₐ[A] E.R) := by
    induction s using Finset.induction_on with
    | empty =>
      let : MulSemiringAction Unit A := {
        smul _ x := x
        one_smul _ := rfl
        mul_smul _ _ _ := rfl
        smul_zero _ := rfl
        smul_add _ _ _ := rfl
        smul_one _ := rfl
        smul_mul _ _ _ := rfl }
      have : SMulCommClass Unit A A := ⟨fun _ _ _ ↦ rfl⟩
      have : Algebra.IsInvariant A A Unit := ⟨fun a _ ↦ ⟨a, rfl⟩⟩
      exact ⟨{R := A, G := Unit, inj := injective_id}, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨E, hE⟩ := ih
      obtain ⟨F, ⟨f⟩, g⟩ := pair E (D i)
      refine ⟨F, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact g
      obtain ⟨u⟩ := hE j hj
      exact ⟨f.comp u⟩
  obtain ⟨E, hE⟩ := h Finset.univ
  exact ⟨E, fun i ↦ hE i (Finset.mem_univ _)⟩

end TowerCover
end ScottishTwenty.Solvable
end
