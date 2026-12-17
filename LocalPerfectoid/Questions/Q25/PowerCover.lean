module

public import LocalPerfectoid.Questions.Q25.RankTest

/-! # A finite-level power test for arbitrary dynamical tilde-limits -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

/-- All pullbacks of sections from opens containing the image at some finite level. -/
def PathCone.levelValues (w : aff S Q hQ ⟶ Y) : Set B :=
  (presentationLimitPreAdicSpaceTopIso Q S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hQ).hom.val '' T.images w

theorem level_dense (w : aff S Q hQ ⟶ Y) (hd : Dense (T.images w)) :
    Dense (T.levelValues S Q hQ w) := by
  let I := presentationLimitPreAdicSpaceTopIso Q S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hQ
  intro b
  have he : I.hom.val (I.inv.val b) = b := congrArg (fun g ↦ g.val b) I.inv_hom_id
  rw [← he]
  apply closure_minimal _ (isClosed_closure.preimage I.hom.property) (hd _)
  intro x hx
  exact subset_closure ⟨x, hx, rfl⟩

variable (p : ℕ) [Fact p.Prime]

/-- At each point one may choose a sheafy chart with dense level sections.
Only the values of finite-level sections enter the approximation inequalities. -/
def PowerCover : Prop :=
  ∀ y : Y, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : aff S Q hQ ⟶ Y), IsOpenImmersion w ∧ y ∈ Set.range w.base ∧ Dense (T.images w) ∧
      RankTest S (T.levelValues S Q hQ w) p

theorem power_cover_iff : PowerCover T p ↔ PerfectCover T p := by
  constructor
  · intro h y
    obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hd, ht⟩ := h y
    exact ⟨B, _, _, _, _, _, _, _, (rank_iff S (level_dense T S Q hQ w hd)).mpr ht,
      S, hS, Q, hQ, w, hw, hy, hd⟩
  intro h y
  obtain ⟨B, _, _, _, _, _, _, _, hp, S, hS, Q, hQ, w, hw, hy, hd⟩ := h y
  exact ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hd,
    (rank_iff S (level_dense T S Q hQ w hd)).mp hp⟩

/-- The cone may have arbitrary nonaffinoid levels and arbitrary dynamics.
No stable uniformity or periodic open cover is required. -/
theorem tilde_power_iff (hX : isSheafy X) (hY : isSheafy Y) :
    TildeCover T ∧ IsPerfectoidSpace p Y ↔ PowerCover T p :=
  ((power_cover_iff T p).trans (perfect_cover_iff T p hX hY)).symm

theorem space_power_iff (hX : isSheafy X) (hY : isSheafy Y) (h : TildeCover T) :
    IsPerfectoidSpace p Y ↔ PowerCover T p := by
  rw [← tilde_power_iff T p hX hY, and_iff_right h]

end ScottishTwentyFive.Eventual.Rigid
end
