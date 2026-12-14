module

public import LocalPerfectoid.Questions.Q11.ElevenMainDefinitions
public import LocalPerfectoid.Questions.Q11.ElevenSeparated
public import LocalPerfectoid.Questions.Q11.ElevenCompatibility

@[expose] public section

/-!
# Problem 11. A classical open immersion which fails after scalar extension

We use a separated atlas presentation of a rigid space over a polydisc. The
charts are Laurent subdomains, glued by the identity on their full overlaps.
Morphisms from affinoids are expressed by compatible local lifts on a finite
affinoid cover, as in ElevenAtlas. The scalar extension is computed chartwise,
including the overlaps and the maps of the gluing diagram. We certify its
universal property on the coordinate rings.

The result is in the language of these rigid presentations. It does not use
the adic notion of open immersion.
-/

open TauCeti

namespace ScottishEleven

universe u

variable {K L : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {d : ℕ}

theorem scalarExtension (C : ℕ → Chart K d) : ScalarExtension C L :=
  ⟨Chart.baseChange_disc L,fun i ↦ ⟨(C i).extend_isBaseChange L,(C i).extend_inclusion L⟩,
    fun i j ↦ ⟨((C i).inter (C j)).extend_isBaseChange L,(C i).baseChange_inter L (C j),
      (C i).compatible_overlap (C j) L⟩⟩

/-- A negative answer to the scalar-extension question in the classical
affinoid-atlas formulation. Both the original atlas and its scalar extension
have closed diagonal. The given chartwise inclusion is an open immersion
over K and fails to be one after extension to L. -/
theorem problem11 :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (C : ℕ → Chart K 2),
      SeparatedDisc K 2 ∧ Separated C ∧ IsOpenImmersion C ∧ ScalarExtension C L ∧
      SeparatedDisc L 2 ∧ Separated (fun n ↦ (C n).baseChange L) ∧
      ¬ IsOpenImmersion (fun n ↦ (C n).baseChange L) := by
  obtain ⟨K,_,_,_,L,_,_,_,_,C,hC,hL⟩ := counterexample
  exact ⟨K,inferInstance,inferInstance,inferInstance,L,inferInstance,inferInstance,
    inferInstance,inferInstance,C,affinoid_separated isAffinoidAlgebra_tate,separated C,
    isOpenImmersion_iff.mpr hC,scalarExtension C,affinoid_separated isAffinoidAlgebra_tate,
    separated _,fun h ↦ hL (isOpenImmersion_iff.mp h)⟩

end ScottishEleven
