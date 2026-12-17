module
public import LocalPerfectoid.Questions.Q16.PerfGenerators
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! # Open and finite affine covering families on the large site -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory

variable {p : ℕ} [Fact p.Prime]

/-- The v-covering condition on all perfectoid spaces, in its form
tested by finite jointly surjective families over each affinoid. -/
theorem v_cover_iff {T : Space p} (S : Sieve T) :
    S ∈ topology (vTopology p) T ↔
      ∀ (U : Aff p) (a : (affine p).obj U ⟶ T),
        ∃ (ι : Type) (_ : Finite ι) (Y : ι → Aff p) (f : ∀ i, Y i ⟶ U),
          (∀ i, S ((affine p).map (f i) ≫ a)) ∧
          ∀ x, ∃ i, x ∈ Set.range (ptMap (f i)) :=
  ⟨fun h U a ↦ (cover_iff _ _).mp (h U a), fun h U a ↦ (cover_iff _ _).mpr (h U a)⟩

/-- Open covers and the affine finite jointly surjective pro-étale
families generate the full pro-étale topology. -/
theorem pro_generated (K : GrothendieckTopology (Space p)) :
    topology (proTopology p) ≤ K ↔
      (∀ ⦃T : Space p⦄ ⦃S : Sieve T⦄, OpenCover S → S ∈ K T) ∧
      ∀ (X : Aff p) (ι : Type) (_ : Finite ι) (Y : ι → Aff p) (f : ∀ i, Y i ⟶ X),
        (∀ i, ProEtale (B := X) ((Perf.forget p).map (f i))) →
        (∀ x, ∃ i, x ∈ Set.range (ptMap (f i))) →
        (Sieve.ofArrows _ f).functorPushforward (affine p) ∈ K _ := by
  rw [pro_generators]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨h, ?_⟩
    intro X ι hι Y f hf hc
    apply k
    exact (GrothendieckTopology.mem_sInf _ _).mpr fun _ hJ ↦ hJ X ι hι Y f hf hc
  · rintro ⟨h, k⟩
    refine ⟨h, ?_⟩
    have : (affine p).IsCoverDense K := by
      constructor
      intro T
      apply h
      intro x
      obtain ⟨X, i, hi, hx⟩ := T.cover x
      let j : (affine p).obj X ⟶ T := i
      exact ⟨_, j, Presieve.in_coverByImage (affine p) j, hi, hx⟩
    have hp : proTopology p ≤ (affine p).restrictedTopology K := by
      apply sInf_le
      exact fun X ι hι Y f hf hc ↦ Functor.mem_restrictedTopology_iff.mpr (k X ι hι Y f hf hc)
    exact fun X _ hs ↦ Functor.mem_restrictedTopology_iff.mp (hp X hs)

end ScottishSixteen.Support.Perf.Space
end
