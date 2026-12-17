module
public import LocalPerfectoid.Questions.Q25.FinitenessDescent
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyNoetherian
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic

/-! # Iterated finite pullbacks of strongly noetherian affinoids -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition ScottishBook.Question26 Model Local Descent
attribute [local instance] Classical.decEq

variable {Y : PreAdicSpace.{0}}

theorem FiniteOn.tower (f : Y ⟶ Y)
    (hf : ∀ (b : AffineOpen Y) [IsStronglyNoetherian b.B], FiniteOn f b)
    (b : AffineOpen Y) [IsStronglyNoetherian b.B] :
    ∃ a : ℕ → AffineOpen Y, a 0 = b ∧ (∀ n, IsStronglyNoetherian (a n).B) ∧
      (∀ n, Set.range (a n).j.base = {x | (f.base)^[n] x ∈ b.U}) ∧
      ∀ n, ∃ g : (a (n + 1)).A ⟶ (a n).A, g ≫ (a n).j = (a (n + 1)).j ≫ f ∧
        ((a n).pull (a (n + 1)) g).IsFinite := by
  let Z := {a : AffineOpen Y // IsStronglyNoetherian a.B}
  have hstep (z : Z) : ∃ w : Z,
      Set.range w.val.j.base = f.base ⁻¹' Set.range z.val.j.base ∧
      ∃ g : w.val.A ⟶ z.val.A, g ≫ z.val.j = w.val.j ≫ f ∧
        (z.val.pull w.val g).IsFinite := by
    have : IsStronglyNoetherian z.val.B := z.property
    obtain ⟨u, g, hu, hg, hfin⟩ := hf z.val
    have hs :=
      hfin.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
    exact ⟨⟨u, hs⟩, hu, g, hg, hfin⟩
  choose step hstep using hstep
  let z (n : ℕ) := step^[n] (⟨b, inferInstance⟩ : Z)
  have hz (n : ℕ) : z (n + 1) = step (z n) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun n ↦ (z n).val, rfl, fun n ↦ (z n).property, ?_, ?_⟩
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := hstep (z n)
      rw [← hz] at h
      exact h.1.trans (congrArg (Set.preimage f.base) ih)
  · intro n
    have h := hstep (z n)
    rw [← hz] at h
    exact h.2

/-- A strongly noetherian affinoid neighbourhood of a point in a
locally noetherian analytic adic space, as an explicit pair and chart. -/
theorem strong_chart {X : AdicSpace.{0}} (hx : X.IsLocallyNoetherianAnalytic) (x : X.obj) :
    ∃ b : AffineOpen X.obj, IsStronglyNoetherian b.B ∧ x ∈ b.U := by
  obtain ⟨V, hV, hxV⟩ := AdicSpace.isLocallyNoetherianAnalytic_def.mp hx x
  obtain ⟨A, _, _, _, _, _, _, _, hs, S, P, hP, ⟨e⟩⟩ :=
    (isStronglyNoetherianAffinoid_iff _).mp ((mem_propOpens_iff _).mp hV)
  let b : AffineOpen X.obj := {
    B := A
    S := S
    hS := isSheafyForEveryPresentation_of_isStronglyNoetherian S.isRingOfIntegralElements
    Q := P
    hQ := hP
    j := e.inv ≫ X.obj.ofRestrict V.isOpenEmbedding
    hj := inferInstance }
  let y : X.obj.restrict V.isOpenEmbedding := ⟨x, hxV⟩
  refine ⟨b, hs, e.hom.base y, ?_⟩
  exact congrArg (fun g ↦ (X.obj.ofRestrict V.isOpenEmbedding).base (g.base y)) e.hom_inv_id

/-- Finiteness on all strongly noetherian charts supplies a tower
cover without a separate hypothesis on affinoid inverse images. -/
theorem towerCover_of_strong {X : AdicSpace.{0}} (f : X.obj ⟶ X.obj)
    (hx : X.IsLocallyNoetherianAnalytic)
    (hf : ∀ (b : AffineOpen X.obj) [IsStronglyNoetherian b.B], FiniteOn f b) :
    TowerCover f := by
  intro x
  obtain ⟨b, _, hb⟩ := strong_chart hx x
  obtain ⟨a, _, _, ha, _⟩ := FiniteOn.tower f hf b
  exact ⟨b.U, hb, (affine_preimages_iff f b.U).mpr ⟨a, ha⟩⟩

end ScottishTwentyFive.Eventual.Rigid
end
