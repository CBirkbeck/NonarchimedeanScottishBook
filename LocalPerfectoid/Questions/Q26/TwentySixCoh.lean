module

public import TauCeti.Topology.Sheaves.Flasque.Basic
public import TauCeti.Topology.Sheaves.Flasque.Locality
public import TauCeti.Topology.Sheaves.Flasque.ConstantSheaf

/-!
# Positive cohomology of locally constant coefficients

A local presentation by constant sheaves on an irreducible space makes
the underlying sheaf of abelian groups flasque. We also give a criterion
in terms of restrictions alone, useful for a locally presented module.
All vanishing statements concern sheaf cohomology in the category of
abelian sheaves.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace ScottishTwentySix
universe u

variable {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)

/-- An inclusion of a nonempty open induces an isomorphism on sections
in each member of some open cover. -/
def LocalRestrictionIsos : Prop :=
  ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∀ (U V : Opens X) (i : U ⟶ V),
    V ≤ W → Nonempty U → IsIso (F.obj.map i.op)

theorem flasque_local (h : LocalRestrictionIsos F) : F.IsFlasque := by
  refine F.isFlasque_of_locally_flasque fun x => ?_
  obtain ⟨W, hx, hi⟩ := h x
  refine ⟨W, hx, fun U V hUV hVW => (AddCommGrpCat.epi_iff_surjective _).mp ?_⟩
  rcases (U : Set X).eq_empty_or_nonempty with hu | ⟨x, hx⟩
  · exact (F.isTerminalOfEqEmpty (SetLike.coe_injective hu)).isZero.epi _
  · have := hi U V (homOfLE hUV) hVW ⟨⟨x, hx⟩⟩
    infer_instance

theorem acyclic_local (h : LocalRestrictionIsos F) (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{u} F (n+1)) := by
  have := flasque_local F h
  exact TauCeti.Topology.subsingleton_H_succ_of_isFlasque F n

theorem acyclic_open_local (h : LocalRestrictionIsos F) (n : ℕ) (U : Opens X) :
    Subsingleton (CategoryTheory.Sheaf.H'.{u} F (n+1) U) := by
  have := flasque_local F h
  exact TauCeti.Topology.subsingleton_H'_succ_of_isFlasque F n U

theorem flasque (h : ∀ (U V : Opens X) (i : U ⟶ V),
    Nonempty U → IsIso (F.obj.map i.op)) : F.IsFlasque :=
  flasque_local F fun _ => ⟨⊤, trivial, fun U V i _ => h U V i⟩

theorem acyclic (h : ∀ (U V : Opens X) (i : U ⟶ V),
    Nonempty U → IsIso (F.obj.map i.op)) (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{u} F (n+1)) := by
  have := flasque F h
  exact TauCeti.Topology.subsingleton_H_succ_of_isFlasque F n

/-- A sheaf is locally constant if it restricts on a neighbourhood of
each point to a constant sheaf, with the group allowed to vary. -/
def LocallyConstantSheaf : Prop :=
  ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∃ A : AddCommGrpCat.{u},
    Nonempty ((W.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).obj F ≅
      (constantSheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj W))
        AddCommGrpCat.{u}).obj A)

theorem flasque_of_locallyConstant [IrreducibleSpace X] (h : LocallyConstantSheaf F) :
    F.IsFlasque := by
  refine F.isFlasque_of_locally_iso fun x => ?_
  obtain ⟨W, hx, A, e⟩ := h x
  have : Nonempty ((Opens.toTopCat X).obj W) := ⟨⟨x, hx⟩⟩
  have : IrreducibleSpace ((Opens.toTopCat X).obj W) := W.isOpenEmbedding.irreducibleSpace
  exact ⟨W, hx, _, TauCeti.Topology.isFlasque_constantSheaf (X := (Opens.toTopCat X).obj W) A, e⟩

theorem acyclic_of_locallyConstant [IrreducibleSpace X]
    (h : LocallyConstantSheaf F) (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{u} F (n+1)) := by
  have := flasque_of_locallyConstant F h
  exact TauCeti.Topology.subsingleton_H_succ_of_isFlasque F n

theorem acyclic_open_of_locallyConstant [IrreducibleSpace X]
    (h : LocallyConstantSheaf F) (n : ℕ) (U : Opens X) :
    Subsingleton (CategoryTheory.Sheaf.H'.{u} F (n+1) U) := by
  have := flasque_of_locallyConstant F h
  exact TauCeti.Topology.subsingleton_H'_succ_of_isFlasque F n U

end ScottishTwentySix
