module
public import LocalPerfectoid.Questions.Q25.PathGlue
public import LocalPerfectoid.Questions.Q25.Unique

/-! # Local perfectoid charts on the space of paths -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y : PreAdicSpace.{0}} {F : X ⟶ X}

/-- A cover by complete sheafy analytic affinoid opens, with
no invariance condition under the map. -/
def HasAffineCharts (X : PreAdicSpace.{0}) : Prop :=
  ∀ x : X, ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
    (_ : IsTopologicalRing C) (_ : IsTateRing C) (_ : CompleteSpace C) (_ : T2Space C)
    (R : Pair C) (_ : IsSheafyForEveryPresentation R.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus) (w : aff R W hW ⟶ X),
    IsOpenImmersion w ∧ x ∈ Set.range w.base

/-- One affinoid chart on the path space. There is no global
pre-adic space in the data, and no transition maps. -/
structure PerfectPathChart (F : X ⟶ X) (p : ℕ) where
  B : Type
  [ring : CommRing B]
  [uniform : UniformSpace B]
  [add : IsUniformAddGroup B]
  [top : IsTopologicalRing B]
  [tate : IsTateRing B]
  [complete : CompleteSpace B]
  [t2 : T2Space B]
  [perf : IsPerfectoidTateRing p B]
  S : Pair B
  hS : IsSheafyForEveryPresentation S.plus
  Q : PairOfDefinition B
  hQ : Q.ringOfDefinition ≤ S.plus
  L : ℕ → (aff S Q hQ ⟶ X)
  hc : ∀ n, L (n + 1) ≫ F = L n
  u : aff S Q hQ → Paths F.base
  hu : IsOpenEmbedding u
  hl : ∀ x n, (u x).val n = (L n).base x
  hd : Dense (⋃ n, imageSections (L n))

namespace PerfectPathChart

attribute [instance] ring uniform add top tate complete t2 perf

variable {p : ℕ} (c d : PerfectPathChart F p)

abbrev A : PreAdicSpace.{0} := aff c.S c.Q c.hQ

theorem sheafy : isSheafy c.A := sheafy_aff c.S c.hS c.Q c.hQ

theorem unique (U : Opens c.A) (f g : c.A.restrict U.isOpenEmbedding ⟶ d.A)
    (hf : ∀ n, f ≫ d.L n = c.A.ofRestrict U.isOpenEmbedding ≫ c.L n)
    (hg : ∀ n, g ≫ d.L n = c.A.ofRestrict U.isOpenEmbedding ≫ c.L n) : f = g :=
  dense_unique_restrict d.S d.Q d.hQ c.S c.hS c.Q c.hQ U d.L d.hd
    (fun n ↦ (hf n).trans (hg n).symm)

end PerfectPathChart

/-- The chart criterion on point paths, with each path allowed a
different affinoid neighbourhood. -/
def LocalPaths (F : X ⟶ X) (p : ℕ) : Prop :=
  ∀ z : Paths F.base, ∃ c : PerfectPathChart F p, z ∈ Set.range c.u

/-- Perfectoid path charts also suffice as an open neighbourhood basis. -/
def LocalPathBasis (F : X ⟶ X) (p : ℕ) : Prop :=
  ∀ z : Paths F.base, ∀ O : Opens (Paths F.base), z ∈ O →
    ∃ c : PerfectPathChart F p, z ∈ Set.range c.u ∧ Set.range c.u ⊆ (O : Set (Paths F.base))

theorem LocalPathBasis.localPaths {p : ℕ} (h : LocalPathBasis F p) : LocalPaths F p := by
  intro z
  obtain ⟨c, hc, _⟩ := h z ⊤ trivial
  exact ⟨c, hc⟩

variable (p : ℕ) [Fact p.Prime]

theorem local_basis_of_tilde (T : PathCone F Y) (hX : isSheafy X)
    (h : TildeCover T) (hY : IsPerfectoidSpace p Y) : LocalPathBasis F p := by
  intro z O hz
  obtain ⟨y, rfl⟩ := T.points.surjective z
  let U : Opens Y := ⟨T.points ⁻¹' (O : Set (Paths F.base)), O.isOpen.preimage T.points.continuous⟩
  obtain ⟨B, _, _, _, _, _, _, _, hp, S, hS, Q, hQ, w, hw, ⟨b, hb⟩, ho, hd⟩ :=
    perfect_basis T p hX hY h y U hz
  let c : PerfectPathChart F p := {
    B := B
    S := S
    hS := hS
    Q := Q
    hQ := hQ
    L := fun n ↦ w ≫ T.level n
    hc := fun n ↦ by rw [Category.assoc, T.compat]
    u := T.points ∘ w.base
    hu := T.points.isOpenEmbedding.comp w.isOpenEmbedding
    hl := fun x n ↦ T.at_level (w.base x) n
    hd := hd }
  refine ⟨c, ⟨b, congrArg T.points hb⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ho (Set.mem_range_self x)

theorem local_paths_of_tilde (T : PathCone F Y) (hX : isSheafy X)
    (h : TildeCover T) (hY : IsPerfectoidSpace p Y) : LocalPaths F p :=
  (local_basis_of_tilde p T hX h hY).localPaths

end ScottishTwentyFive.Eventual.Rigid
end
