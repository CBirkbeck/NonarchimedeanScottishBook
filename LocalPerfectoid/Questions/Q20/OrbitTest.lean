module
public import LocalPerfectoid.Questions.Q20.FiniteOrbit

/-! # The finite reduced group test over a fixed perfectoid Tate base -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

/-- It suffices to descend along finite group actions on reduced *finite*
algebras. Neither the Swan object nor an initial integral algebra need
be finite as modules. -/
theorem finite_iff_reduced (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    FiniteCase p w hw ↔
      ∀ (G B : Type) [Group G] [Fintype G] [CommRing B] [Algebra A B] [Module.Finite A B]
        [IsReduced B] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
        Injective (algebraMap A B) → Statement p w hw B := by
  constructor
  · intro h G B _ _ _ _ _ _ _ _ _ _
    exact h B
  intro h
  apply finite_iff_symmetric.mpr
  intro n D _ _ _ _ _ _ hi hs
  have : IsReduced D := reduced_of_swan hs
  apply Image.generated w hw Set.univ
  · intro x _
    let G := Equiv.Perm (Fin n)
    obtain ⟨C,_,_,_,_,hin,hx⟩ := finite_orbit G hi x
    have : IsReduced C := ⟨fun z hz ↦ Subtype.ext (IsNilpotent.eq_zero (hz.map C.val))⟩
    exact (h G C hin).hit hs C.val ⟨x,hx⟩
  · intro q hq b
    let c : Algebra.adjoin A (Set.univ : Set D) := ⟨b,Algebra.subset_adjoin trivial⟩
    refine ⟨1,c,hq.one_notMem,?_⟩
    rw [map_one,one_mul,show algebraMap _ D c = b from rfl,sub_self]
    exact Ideal.zero_mem _

end ScottishTwenty.Shell
end
