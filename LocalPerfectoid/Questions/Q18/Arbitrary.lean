module
public import LocalPerfectoid.Questions.Q18.FrameSteps
public import LocalPerfectoid.Questions.Q18.SuccessiveLimit

/-! # The full analytic frame tower on an arbitrary stably uniform base -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] (S : Pair R)
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] {p d : ℕ} [Fact p.Prime]
attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- The full frame functor at every level of a finite free local system
on the small analytic étale site is represented by a finite étale pair.
The transitions are finite étale surjections. The trace criterion for
their completed union needs no connectedness or geometric base point. -/
theorem arbitrary_frame_tower (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n + 1) ⟶ L n)
    (hl : ∀ n, HasLocalLifts (f n))
    (h : ∀ n, FiniteLocal (L n) (Frames.Vectors p d n)) :
    ∃ (B : ℕ → CommAlgCat.FiniteEtale.{0} R) (t : ∀ n, B n ⟶ B (n + 1))
      (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
      (φ : ∀ n U, (U ⟶ obj (standard S (B n))) ≃ FullFrame (L n) p d n U),
      (∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ obj (standard S (B n))),
        φ n V (u ≫ a) = pullFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ obj (standard S (B (n + 1)))) j,
        (φ n U (a ≫ transition t S n (n + 1) (Nat.le_succ _))).val j =
          (f n).hom.app (op U) ((φ (n + 1) U a).val j)) ∧
      (∀ n, AdicSpace.IsFiniteEtale (Affinoid.adic S (B n)).hom ∧
        Function.Surjective (Affinoid.adic S (B n)).hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (Site.adic (transition t S i j hij)) ∧
        Function.Surjective (base (transition t S i j hij))) ∧
      (∀ {π : R} (hπ : IsPseudoUniformizer π),
        Perfectoid.IsPerfectoidTateRing p (Total t S hs hπ) ↔
          TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t)) := by
  choose B w hw using fun n ↦ standard_works (h n)
  choose t hs ht using fun n ↦ frame_arrow (h (n + 1)) (h n) (f n) (hl n)
    (w (n + 1)) (hw (n + 1)) (w n) (hw n)
  let φ (n : ℕ) (U : Etale S) :
      (U ⟶ obj (standard S (B n))) ≃ FullFrame (L n) p d n U :=
    Equiv.ofBijective (fun a ↦ pullFrame a (w n))
      ⟨fun _ b he ↦ (hw n U (pullFrame b (w n))).unique he rfl, fun q ↦ (hw n U q).exists⟩
  refine ⟨B, t, hs, φ, ?_, ?_, fun n ↦ ⟨Affinoid.etale S _, frame_surjective (h n) (w n) (hw n)⟩,
    fun i j hij ↦ ⟨finite t S i j hij, onto t S hs i j hij⟩,
    fun hπ ↦ criterion t S hs hπ p⟩
  · intro n U V u a
    refine Subtype.ext (funext fun j ↦ ?_)
    change (L n).obj.map (u ≫ a).op ((w n).val j) =
      (L n).obj.map u.op ((L n).obj.map a.op ((w n).val j))
    rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
  · intro n U a j
    change (L n).obj.map (a ≫ transition t S n (n + 1) (Nat.le_succ _)).op ((w n).val j) =
      (f n).hom.app (op U) ((L (n + 1)).obj.map a.op ((w (n + 1)).val j))
    unfold transition
    rw [seq_step, op_comp, Functor.map_comp, AddCommGrpCat.comp_apply, ht,
      ← AddCommGrpCat.comp_apply, ← (f n).hom.naturality, AddCommGrpCat.comp_apply]

end ScottishEighteen.Affinoid
end
