module
public import LocalPerfectoid.Questions.Q25.JointGraph

/-! # Common sections from a finite stage -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C) (hR : IsSheafyForEveryPresentation R.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable {X Z : PreAdicSpace.{0}}

local notation "I" => presentationLimitPreAdicSpaceTopIso W R.plus
  R.isRingOfIntegralElements.isPowerBounded_of_mem hW
local notation "J" => presentationLimitPreAdicSpaceTopIso Q S.plus
  S.isRingOfIntegralElements.isPowerBounded_of_mem hQ

/-- The ring of pairs represented by a single ambient section. -/
def joint (l : aff R W hW ⟶ X) (m : aff S Q hQ ⟶ X) : Subring (C × B) where
  carrier := {x | ∃ (U : Opens X) (h : ⊤ ≤ (Opens.map l.base).obj U)
    (k : ⊤ ≤ (Opens.map m.base).obj U) (a : X.toRingPresheafedSpace.presheaf.obj (op U)),
    (pullToChart R W hW l U h a, pullToChart S Q hQ m U k a) = x}
  one_mem' := ⟨⊤, le_rfl, le_rfl, 1, Prod.ext (map_one (pullToChart R W hW l ⊤ le_rfl))
      (map_one (pullToChart S Q hQ m ⊤ le_rfl))⟩
  zero_mem' := ⟨⊤, le_rfl, le_rfl, 0, Prod.ext (map_zero (pullToChart R W hW l ⊤ le_rfl))
      (map_zero (pullToChart S Q hQ m ⊤ le_rfl))⟩
  neg_mem' := by
    rintro _ ⟨U, h, k, u, rfl⟩
    exact ⟨U, h, k, -u, Prod.ext (map_neg (pullToChart R W hW l _ h) u)
      (map_neg (pullToChart S Q hQ m _ k) u)⟩
  add_mem' := by
    rintro _ _ ⟨U, hU, kU, u, rfl⟩ ⟨V, hV, kV, v, rfl⟩
    have h : ⊤ ≤ (Opens.map l.base).obj (U ⊓ V) := fun z hz ↦ ⟨hU hz, hV hz⟩
    have k : ⊤ ≤ (Opens.map m.base).obj (U ⊓ V) := fun z hz ↦ ⟨kU hz, kV hz⟩
    refine ⟨U ⊓ V, h, k, X.toRingPresheafedSpace.presheaf.map (U.infLELeft V).op u +
      X.toRingPresheafedSpace.presheaf.map (U.infLERight V).op v, ?_⟩
    apply Prod.ext
    · exact (map_add (pullToChart R W hW l _ h) _ _).trans (congrArg₂ (· + ·)
        (congrArg (I).hom.val (induced_res l U hU h inf_le_left u))
        (congrArg (I).hom.val (induced_res l V hV h inf_le_right v)))
    · exact (map_add (pullToChart S Q hQ m _ k) _ _).trans (congrArg₂ (· + ·)
        (congrArg (J).hom.val (induced_res m U kU k inf_le_left u))
        (congrArg (J).hom.val (induced_res m V kV k inf_le_right v)))
  mul_mem' := by
    rintro _ _ ⟨U, hU, kU, u, rfl⟩ ⟨V, hV, kV, v, rfl⟩
    have h : ⊤ ≤ (Opens.map l.base).obj (U ⊓ V) := fun z hz ↦ ⟨hU hz, hV hz⟩
    have k : ⊤ ≤ (Opens.map m.base).obj (U ⊓ V) := fun z hz ↦ ⟨kU hz, kV hz⟩
    refine ⟨U ⊓ V, h, k, X.toRingPresheafedSpace.presheaf.map (U.infLELeft V).op u *
      X.toRingPresheafedSpace.presheaf.map (U.infLERight V).op v, ?_⟩
    apply Prod.ext
    · exact (map_mul (pullToChart R W hW l _ h) _ _).trans (congrArg₂ (· * ·)
        (congrArg (I).hom.val (induced_res l U hU h inf_le_left u))
        (congrArg (I).hom.val (induced_res l V hV h inf_le_right v)))
    · exact (map_mul (pullToChart S Q hQ m _ k) _ _).trans (congrArg₂ (· * ·)
        (congrArg (J).hom.val (induced_res m U kU k inf_le_left u))
        (congrArg (J).hom.val (induced_res m V kV k inf_le_right v)))

variable (F : X ⟶ X) (L : ℕ → (aff R W hW ⟶ X)) (M : ℕ → (aff S Q hQ ⟶ X))
    (hl : ∀ n, L (n + 1) ≫ F = L n) (hm : ∀ n, M (n + 1) ≫ F = M n)

include hl hm in
theorem joint_mem (x : C × B) :
    x ∈ ⨆ i, joint R W hW S Q hQ (L i) (M i) ↔ ∃ i, x ∈ joint R W hW S Q hQ (L i) (M i) := by
  have h : Monotone (fun i ↦ joint R W hW S Q hQ (L i) (M i)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [← hl n, ← hm n]
    rintro _ ⟨U, h, k, a, rfl⟩
    exact ⟨(Opens.map F.base).obj U, h, k, (F.c.app (op U)).hom.val a, rfl⟩
  exact Subring.mem_iSup_of_directed h.directed_le

end ScottishTwentyFive.Eventual.Rigid
end
