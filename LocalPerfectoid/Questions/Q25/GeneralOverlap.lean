module
public import LocalPerfectoid.Questions.Q25.MapsLevels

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

    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [IsPerfectoidTateRing p B]

include p in
/-- A point whose path lies in another dense chart has an open neighbourhood
mapping into that chart over all levels. -/
theorem overlap_general (R : Pair C) (_hR : IsSheafyForEveryPresentation R.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (hX : isSheafy X) (F : X ⟶ X)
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
    (x : aff S Q hQ) (hx : v x ∈ Set.range u) :
    ∃ U : Opens (aff S Q hQ), x ∈ U ∧
      ∃ f : (aff S Q hQ).restrict U.isOpenEmbedding ⟶ aff R W hW,
        ∀ n, f ≫ L n = (aff S Q hQ).ofRestrict U.isOpenEmbedding ≫ M n := by
  let O : Opens (spa S.plus) := ⟨v ⁻¹' Set.range u, hu.isOpen_range.preimage hv⟩
  obtain ⟨D, _, _, _, _, _, _, _, T, hT, P, hP, j, hj, hx', hO, hp, hf⟩ :=
    refine_top S hS Q hQ x O hx
  have hD : IsPerfectoidTateRing p D := hp p inferInstance
  have := IsPerfectoidTateRing.isUniform p (R := D)
  have := IsPerfectoidTateRing.isUniform p (R := C)
  let v' : aff T P hP → Paths F.base := v ∘ j.base
  have hv' : Continuous v' := hv.comp j.isOpenEmbedding.continuous
  have hs : Set.range v' ⊆ Set.range u := by
    rintro _ ⟨z, rfl⟩
    exact hO (Set.mem_range_self z)
  let N := fun n ↦ j ≫ M n
  have hvn (z : aff T P hP) (n : ℕ) : (v' z).val n = (N n).base z := hvm _ _
  have hn (i) : N (i + 1) ≫ F = N i := by unfold N; rw [Category.assoc, hm]
  obtain ⟨k, hk⟩ := weak_lift R W hW T hT P hP hX F L N hl hn hd
    (subset_stage F L N u v' hul hvn hs)
  have heq := maps_levels p R W hW T hT P hP hX F L N hl hn hA hd u v' hu hv' hul hvn hs
    (f := k) hk
  let U : Opens (aff S Q hQ) := ⟨Set.range j.base, j.isOpenEmbedding.isOpen_range⟩
  let i := IsOpenImmersion.isoRestrictOfRangeEq j (O := U) rfl
  have he : i.inv ≫ j = (aff S Q hQ).ofRestrict U.isOpenEmbedding :=
    IsOpenImmersion.isoRestrictOfRangeEq_inv_comp j (O := U) rfl
  refine ⟨U, hx', i.inv ≫ k, fun n ↦ ?_⟩
  rw [Category.assoc, heq]
  unfold N
  rw [← Category.assoc, he]

end ScottishTwentyFive.Eventual.Rigid
end
