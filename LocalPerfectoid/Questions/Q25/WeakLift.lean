module
public import LocalPerfectoid.Questions.Q25.JointUnit

/-! # Lifting finite-level sections between uniform charts -/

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

local notation "I" => presentationLimitPreAdicSpaceTopIso W R.plus
  R.isRingOfIntegralElements.isPowerBounded_of_mem hW
local notation "J" => presentationLimitPreAdicSpaceTopIso Q S.plus
  S.isRingOfIntegralElements.isPowerBounded_of_mem hQ
variable [IsUniform C] [IsUniform B] (hX : isSheafy X)
variable (F : X ⟶ X) (L : ℕ → (aff R W hW ⟶ X)) (M : ℕ → (aff S Q hQ ⟶ X))
    (hl : ∀ n, L (n+1) ≫ F = L n) (hm : ∀ n, M (n+1) ≫ F = M n)
local notation "G" => (⨆ i, joint R W hW S Q hQ (L i) (M i) : Subring (C × B))

include hS hX hl hm in
/-- Lift one local cone to another, preserving all finite-stage sections
on the larger chart. No affine neighbourhood of an entire level is needed. -/
theorem weak_lift
    (hd : Dense (⋃ n, imageSections (L n)))
    (hs : ∀ n, Set.range (M n).base ⊆ Set.range (L n).base) :
    ∃ f : aff S Q hQ ⟶ aff R W hW, ∀ (n : ℕ) (U : Opens X)
      (h : ⊤ ≤ (Opens.map (L n).base).obj U) (k : ⊤ ≤ (Opens.map (M n).base).obj U)
      (a : X.toRingPresheafedSpace.presheaf.obj (op U)),
      f.appTop (induced (L n) U h a) = induced (M n) U k a := by
  have hp (x : G) (hx : x.val.1 ∈ R.plus) : x.val.2 ∈ S.plus := by
    obtain ⟨i,hi⟩ := (joint_mem R W hW S Q hQ F L M hl hm _).mp x.property
    exact joint_plus R W hW S Q hQ (L i) (M i) (hs i) _ hi hx
  obtain ⟨π,hπ,ht⟩ := joint_parameter R W hW S Q hQ L M hX hd hs
  obtain ⟨θ,hθ,hθp,he⟩ := extend_joint R S G hp
    (joint_dense R W hW S Q hQ L M hd hs) π hπ ht
  let χ : Pair.Hom R S := ⟨θ,hθ,hθp⟩
  let f := presentationLimitPreAdicSpacePairComap W Q hW hQ (hS.isSheaf Q hQ) χ
  refine ⟨f,?_⟩
  intro n U h k a
  have hh : θ (pullToChart R W hW (L n) U h a) = pullToChart S Q hQ (M n) U k a :=
    he ⟨_,(joint_mem R W hW S Q hQ F L M hl hm _).mpr ⟨n,U,h,k,a,rfl⟩⟩
  have he' : presentationLimitAppTop W R.plus R.isRingOfIntegralElements.isPowerBounded_of_mem
      hW f (pullToChart R W hW (L n) U h a) = (J).inv.val (pullToChart S Q hQ (M n) U k a) := by
    unfold f
    rw [presentationLimitAppTop_pairComap,RingHom.comp_apply]
    exact congrArg (J).inv.val hh
  rw [presentationLimitAppTop_eq_appTop_comp,RingHom.comp_apply] at he'
  unfold pullToChart at he'
  simp only [RingHom.comp_apply] at he'
  erw [presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply,
    presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply] at he'
  exact he'

end ScottishTwentyFive.Eventual.Rigid
end
