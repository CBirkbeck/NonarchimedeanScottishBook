module
public import LocalPerfectoid.Questions.Q18.TotalFunctor

/-! # Full frames on the completed tower, starting with local systems -/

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
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

/-- If the trace test holds, the canonical completed pair itself
presents an affinoid perfectoid space. -/
theorem perfectoid_total {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
    (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)
    (hc : TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t)) :
    IsPerfectoidAffinoid p (ofPair (totalPair t S hs hπ) (sheafyTotal S t hs hπ hc)).obj := by
  have hp := (Successive.criterion t S hs hπ p).mpr hc
  let hT := sheafyTotal S t hs hπ hc
  let e := ofPairIsoOfPresentation (totalPair t S hs hπ) hT hT.exists_compatible_isSheaf.choose
    hT.exists_compatible_isSheaf.choose_spec.1
  exact ⟨Total t S hs hπ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hp, totalPair t S hs hπ, hT,
    hT.exists_compatible_isSheaf.choose, hT.exists_compatible_isSheaf.choose_spec.1,
    ⟨⟨e.hom.hom, e.inv.hom, congrArg (fun u ↦ u.hom) e.hom_inv_id,
      congrArg (fun u ↦ u.hom) e.inv_hom_id⟩⟩⟩

/-- The full frame tower represents compatible frames on the entire
small analytic étale site. Whenever its completed pair is sheafy,
the actual adic target represents the same functor. A passing trace
test supplies such a target with a perfectoid coordinate ring. -/
theorem completed_frames (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n)
    (h : CofinalFree L p) (hq : ∀ n, IsReductionQuotient (f n) p n) :
    ∃ (B : ℕ → CommAlgCat.FiniteEtale.{0} R) (t : ∀ n, B n ⟶ B (n+1))
      (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
      (_ : MorphismFamily.presheaf S t ≅ FrameFamily.presheaf L f p),
      (∀ n, AdicSpace.IsFiniteEtale (Affinoid.adic S (B n)).hom ∧
        Function.Surjective (Affinoid.adic S (B n)).hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (Site.adic (transition t S i j hij)) ∧
        Function.Surjective (base (transition t S i j hij))) ∧
      ∀ {π : R} (hπ : IsPseudoUniformizer π),
        (IsPerfectoidTateRing p (Total t S hs hπ) ↔
          TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t)) ∧
        (∀ hT : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus,
          Presieve.IsSheaf (etaleSite S) (TotalMaps.presheaf S t hs hπ hT) ∧
          Nonempty (TotalMaps.presheaf S t hs hπ hT ≅ FrameFamily.presheaf L f p)) ∧
        (TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t) →
          ∃ hT : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus,
            IsPerfectoidAffinoid p (ofPair (totalPair t S hs hπ) hT).obj ∧
            Nonempty (TotalMaps.presheaf S t hs hπ hT ≅ FrameFamily.presheaf L f p)) := by
  obtain ⟨B,t,hs,φ,hn,hc,hb,ht,hcrit⟩ := cofinal_quotient_frame_tower S L f h hq
  let e := frameFamiliesIso S t L f φ hc hn
  refine ⟨B,t,hs,e,hb,ht,fun hπ ↦ ⟨hcrit hπ,fun hT ↦ ⟨
    Presieve.isSheaf_iso _ (adicAllIso S t hs hπ hT ≪≫ e).symm (FrameFamily.isSheaf L f p),
    ⟨adicAllIso S t hs hπ hT ≪≫ e⟩⟩,fun c ↦ ?_⟩⟩
  exact ⟨sheafyTotal S t hs hπ c, perfectoid_total S t hs hπ c,
    ⟨adicAllIso S t hs hπ _ ≪≫ e⟩⟩

end ScottishEighteen.Affinoid
end
