module
public import LocalPerfectoid.Questions.Q25.WeakLift
public import LocalPerfectoid.Questions.Q25.SharedSections

/-! # Lifting over charts with affinoid level images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite

set_option maxHeartbeats 1800000

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C) (hR : IsSheafyForEveryPresentation R.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable {X Z : PreAdicSpace.{0}}

variable [IsUniform C] [IsUniform B] (hX : isSheafy X)
variable (F : X ⟶ X) (L : ℕ → (aff R W hW ⟶ X)) (M : ℕ → (aff S Q hQ ⟶ X))
    (hl : ∀ n, L (n+1) ≫ F = L n) (hm : ∀ n, M (n+1) ≫ F = M n)

include hS hX hl hm in
/-- Stagewise inclusion suffices for a morphism of uniform charts if the
larger chart projects into some affinoid at each stage. -/
theorem dense_lift (ha : ∀ n, InAffine (L n))
    (hd : Dense (⋃ n, imageSections (L n)))
    (hs : ∀ n, Set.range (M n).base ⊆ Set.range (L n).base) :
    ∃ f : aff S Q hQ ⟶ aff R W hW, ∀ n, f ≫ L n = M n := by
  obtain ⟨f,hf⟩ := weak_lift R W hW S hS Q hQ hX F L M hl hm hd hs
  refine ⟨f,fun n ↦ ?_⟩
  obtain ⟨D,_,_,_,_,_,_,_,T,_,P,hP,w,hw,hr⟩ := ha n
  exact SharesSections.stage T P hP (sheafy_aff S hS Q hQ) w
    (show SharesSections f L M from hf) n hr (hs n)

end ScottishTwentyFive.Eventual.Rigid
end
