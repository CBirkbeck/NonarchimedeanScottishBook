module
public import LocalPerfectoid.Questions.Q25.SharedSections
public import LocalPerfectoid.Questions.Q25.WeakLift

/-! # Local maps on intersecting perfectoid path charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

variable (p : ℕ) [Fact p.Prime]
    {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [IsPerfectoidTateRing p C]
    (R : Pair C) (hR : IsSheafyForEveryPresentation R.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [IsPerfectoidTateRing p B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

include p hS in
/-- A lift compatible with finite-level section pullbacks is already a lift
of the full morphisms, provided the source path range lies in the target's.
The ambient affinoid chart may be chosen afresh at each point and level. -/
theorem maps_levels (hX : isSheafy X) (F : X ⟶ X)
    (L : ℕ → (aff R W hW ⟶ X)) (M : ℕ → (aff S Q hQ ⟶ X))
    (hl : ∀ n, L (n + 1) ≫ F = L n) (hm : ∀ n, M (n + 1) ≫ F = M n)
    (hA : ∀ x : X, ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : IsTateRing C) (_ : CompleteSpace C) (_ : T2Space C)
      (R : Pair C) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
      (w : aff R W hW ⟶ X), IsOpenImmersion w ∧ x ∈ Set.range w.base) (hd : Dense
        (⋃ n, imageSections (L n)))
    (u : aff R W hW → Paths F.base) (v : aff S Q hQ → Paths F.base)
    (hu : IsOpenEmbedding u) (hv : Continuous v)
    (hul : ∀ x n, (u x).val n = (L n).base x)
    (hvm : ∀ y n, (v y).val n = (M n).base y)
    (hvu : Set.range v ⊆ Set.range u)
    {f : aff S Q hQ ⟶ aff R W hW} (hf : SharesSections f L M) (n : ℕ) :
    f ≫ L n = M n := by
  have := LocalPerfectoid.ScottishBook.Step.stable p C
  have hs := subset_stage F L M u v hul hvm hvu
  apply hom_ext_of_forall_exists_isOpenImmersion (sheafy_aff S hS Q hQ)
  intro x
  obtain ⟨y, hy⟩ := hvu (Set.mem_range_self x)
  obtain ⟨A, _, _, _, _, _, _, _, P, hP, G, hG, w, hw, hw'⟩ := hA ((L n).base y)
  let U : Opens X := ⟨Set.range w.base, w.isOpenEmbedding.isOpen_range⟩
  obtain ⟨D, _, _, _, _, _, _, _, hD, T, hT, I, hI, j, hj, ⟨z, hz⟩, hU, hj'⟩ :=
    stable_refinement R W hW y ((Opens.map (L n).base).obj U) hw'
  let u' : aff T I hI → Paths F.base := u ∘ j.base
  have hu' : IsOpenEmbedding u' := hu.comp j.isOpenEmbedding
  have hx : v x ∈ Set.range u' := ⟨z, by simp only [u', Function.comp_apply, hz, hy]⟩
  have hul' (z : aff T I hI) (m : ℕ) : (u' z).val m = (j ≫ L m).base z :=
    hul _ _
  obtain ⟨E, _, _, _, _, _, _, _, hp, N, hN, H, hH, k, hk, hx', hs', _⟩ :=
    refine_overlap p S hS Q hQ F M (fun m ↦ j ≫ L m) v u' hv hu' hvm hul' x hx
  have := IsPerfectoidTateRing.isUniform p (R := E)
  have hd' := stage_refinement F R W hW T I hI j L hl hX hd hj'
  have hl' (i) : (j ≫ L (i + 1)) ≫ F = j ≫ L i := by rw [Category.assoc, hl]
  have hm' (i) : (k ≫ M (i + 1)) ≫ F = k ≫ M i := by rw [Category.assoc, hm]
  obtain ⟨a, ha⟩ := weak_lift T I hI N hN H hH hX F (fun m ↦ j ≫ L m)
    (fun m ↦ k ≫ M m) hl' hm' hd' hs'
  have he : SharesSections a (fun m ↦ j ≫ L m) (fun m ↦ k ≫ M m) := ha
  have hE := sheafy_aff N hN H hH
  have hcomp := SharesSections.compatible R W hW hE hf hd hs j k he
  have hjw : Set.range (j ≫ L n).base ⊆ Set.range w.base := by
    rintro _ ⟨t, rfl⟩
    exact hU (Set.mem_range_self t)
  have heq : a ≫ j ≫ L n = k ≫ M n := SharesSections.stage P G hG hE w he n hjw (hs' n)
  refine ⟨_, k, hk, hx', ?_⟩
  rw [← Category.assoc, hcomp, Category.assoc, heq]

end ScottishTwentyFive.Eventual.Rigid
end
