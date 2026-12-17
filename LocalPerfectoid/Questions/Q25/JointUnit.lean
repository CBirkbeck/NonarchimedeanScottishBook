module
public import LocalPerfectoid.Questions.Q25.JointValues
public import LocalPerfectoid.Questions.Q25.DenseSections

/-! # A topologically nilpotent unit on the joint graph -/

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
variable (F : X ⟶ X) (L : ℕ → (aff R W hW ⟶ X)) (M : ℕ → (aff S Q hQ ⟶ X))
    (hl : ∀ n, L (n + 1) ≫ F = L n) (hm : ∀ n, M (n + 1) ≫ F = M n)
local notation "G" => (⨆ i, joint R W hW S Q hQ (L i) (M i) : Subring (C × B))

theorem joint_dense
    (hd : Dense (⋃ n, imageSections (L n)))
    (hs : ∀ n, Set.range (M n).base ⊆ Set.range (L n).base) :
    DenseRange (fun x : G ↦ x.val.1) := by
  intro c
  have he : (I).hom.val ((I).inv.val c) = c := congrArg (fun g ↦ g.val c) (I).inv_hom_id
  rw [← he]
  apply closure_minimal _ (isClosed_closure.preimage (I).hom.property) (hd _)
  intro x hx
  obtain ⟨i, U, h, a, rfl⟩ := Set.mem_iUnion.mp hx
  have k := on_smaller R W hW S Q hQ (L i) (M i) (hs i) U h
  exact subset_closure ⟨⟨_, le_iSup (fun j ↦ joint R W hW S Q hQ (L j) (M j)) i
    (show (_, pullToChart S Q hQ (M i) U k a) ∈ joint R W hW S Q hQ (L i) (M i)
      from ⟨U, h, k, a, rfl⟩)⟩, rfl⟩

/-- A single topologically nilpotent unit suffices for the closed embedding.
The inverse must also come from a stage, so we shrink the representing open. -/
theorem joint_parameter (hX : isSheafy X)
    (hd : Dense (⋃ n, imageSections (L n)))
    (hs : ∀ n, Set.range (M n).base ⊆ Set.range (L n).base) :
    ∃ π : G, IsUnit π ∧ IsTopologicallyNilpotent π.val := by
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := C)
  have hup : u ∈ powerBoundedSubring C := mem_powerBoundedSubring.mpr
    (R.isRingOfIntegralElements.isPowerBounded_of_mem
      (R.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hu.isTopologicallyNilpotent))
  have hD : Dense ((I).hom.val '' (⋃ n, imageSections (L n))) := by
    intro c
    have he : (I).hom.val ((I).inv.val c) = c := congrArg (fun g ↦ g.val c) (I).inv_hom_id
    rw [← he]
    apply closure_minimal _ (isClosed_closure.preimage (I).hom.property) (hd _)
    intro x hx
    exact subset_closure ⟨x, hx, rfl⟩
  obtain ⟨v, ⟨y, hy, he⟩, hv, _⟩ := section_parameter hD ⟨u, hup⟩ hu
  obtain ⟨i, U, h, a, rfl⟩ := Set.mem_iUnion.mp hy
  have ha : IsPseudoUniformizer (pullToChart R W hW (L i) U h a) := he.symm ▸ hv
  have hunit : IsUnit (induced (L i) U h a) := by
    have hh := ha.isUnit.map (I).inv.val
    change IsUnit ((I).inv.val ((I).hom.val _)) at hh
    rwa [presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply] at hh
  obtain ⟨V, j, b, hb⟩ := induced_unit (L i) U h hX a hunit
  have k := on_smaller R W hW S Q hQ (L i) (M i) (hs i) V j
  let d := X.toRingPresheafedSpace.presheaf.map (homOfLE b).op a
  have hn : IsTopologicallyNilpotent (pullToChart R W hW (L i) V j d) := by
    change IsTopologicallyNilpotent ((I).hom.val (induced (L i) V j _))
    unfold d
    erw [induced_res (L i) U h j b a]
    exact ha.isTopologicallyNilpotent
  have hn' := joint_nil R W hW S Q hQ (L i) (M i) (hs i) V j k d hn
  let r := ((pullToChart R W hW (L i) V j).prod (pullToChart S Q hQ (M i) V k)).codRestrict
    G (fun t ↦ le_iSup (fun q ↦ joint R W hW S Q hQ (L q) (M q)) i ⟨V, j, k, t, rfl⟩)
  exact ⟨r d, hb.map r, Filter.Tendsto.prodMk_nhds hn hn'⟩

end ScottishTwentyFive.Eventual.Rigid
end
