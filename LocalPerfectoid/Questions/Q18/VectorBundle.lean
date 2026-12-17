module

public import LocalPerfectoid.Questions.Q18.VectorRetraction

/-! # Literal total spaces of vectors in a local system -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid
open CategoryTheory TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.Perfectoid
open Site Successive ScottishBook.Question26

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R]
    (S : Pair R) {p : ℕ} [Fact p.Prime]

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000

/-- The completed tower of all vectors, including zero, is perfectoid if and
only if the base is. This holds for any presentation by finite étale covers
representing the compatible vectors on the small analytic étale site. -/
theorem vector_perfectoid_iff {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (t : ∀ n, B n ⟶ B (n+1))
    (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)
    {L : ℕ → AbSheaf (S := S)} {f : ∀ n, L (n+1) ⟶ L n}
    (e : MorphismFamily.presheaf S t ≅ VectorFamily.presheaf L f) :
    IsPerfectoidTateRing p (Total t S hs hπ) ↔ IsPerfectoidTateRing p R :=
  perfectoid_iff_of_section S t hs hπ p (zeroVectorSection S t e)

/-- Construct the finite étale tower, identify its sheaf of compatible
points and test perfectoidness using the base alone. No constant rank
or connectedness of the base is required. -/
theorem completed_vectors (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n)
    (h : CofinalFree L p) (hq : ∀ n, IsReductionQuotient (f n) p n) :
    ∃ (B : ℕ → CommAlgCat.FiniteEtale.{0} R) (t : ∀ n, B n ⟶ B (n+1))
      (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
      (_ : MorphismFamily.presheaf S t ≅ VectorFamily.presheaf L f),
      (∀ n, AdicSpace.IsFiniteEtale (Affinoid.adic S (B n)).hom ∧
        Function.Surjective (Affinoid.adic S (B n)).hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (Site.adic (transition t S i j hij)) ∧
        Function.Surjective (base (transition t S i j hij))) ∧
      ∀ {π : R} (hπ : IsPseudoUniformizer π),
        Nonempty (TotalHom t S hs hπ S (Pair.Hom.id S)) ∧
        (IsPerfectoidTateRing p (Total t S hs hπ) ↔ IsPerfectoidTateRing p R) ∧
        (TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t) ↔ IsPerfectoidTateRing p R) ∧
        (∀ hT : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus,
          Presieve.IsSheaf (etaleSite S) (TotalMaps.presheaf S t hs hπ hT) ∧
          Nonempty (TotalMaps.presheaf S t hs hπ hT ≅ VectorFamily.presheaf L f)) ∧
        (IsPerfectoidTateRing p R →
          ∃ hT : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus,
            IsPerfectoidAffinoid p (ofPair (totalPair t S hs hπ) hT).obj ∧
            Nonempty (TotalMaps.presheaf S t hs hπ hT ≅ VectorFamily.presheaf L f)) := by
  obtain ⟨B,t,hs,φ,hn,hc,hb,ht⟩ := vector_tower S L f h hq
  let e := vectorFamiliesIso S t L f φ hc hn
  refine ⟨B,t,hs,e,hb,ht,fun hπ ↦ ?_⟩
  have he := vector_perfectoid_iff (p := p) S t hs hπ e
  have htr := (criterion t S hs hπ p).symm.trans he
  refine ⟨⟨sectionHom S t hs hπ (zeroVectorSection S t e)⟩,he,htr,fun hT ↦ ⟨
    Presieve.isSheaf_iso _ (adicAllIso S t hs hπ hT ≪≫ e).symm (VectorFamily.isSheaf L f),
    ⟨adicAllIso S t hs hπ hT ≪≫ e⟩⟩,fun hp ↦ ?_⟩
  have c := htr.mpr hp
  exact ⟨sheafyTotal S t hs hπ c, perfectoid_total S t hs hπ c,
    ⟨adicAllIso S t hs hπ _ ≪≫ e⟩⟩

end ScottishEighteen.Affinoid
end
