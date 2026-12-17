module
public import LocalPerfectoid.Questions.Q25.ChartOpen
public import LocalPerfectoid.Questions.Q25.Atlas
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.PairEquiv
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.GlobalSections

/-! # The actual open immersion attached to a dynamical chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)
variable (f : A →+* A) (hv : ∀ n a, v (n + 1) (f a) = v n a)
    (e : spa S.plus → Isometric.compatible f) (ho : IsOpenEmbedding e)
    (he : ∀ y i, ((e y).val i).val = ValuationSpectrum.comap (v i) y.val)

include hv ho he in
/-- Every locally approximable uniform chart mapping homeomorphically to an open
of the path space embeds as an open adic subspace of the dense model.
The morphism respects the specified pullbacks on global sections. -/
theorem chart_comparison [IsUniform B] [IsStablyUniform C]
    (hr : IsSheafyForEveryPresentation R.plus)
    (u : ℕ → A →+* C) (huc : ∀ n, Continuous (u n))
    (hup : ∀ n a, a ∈ powerBoundedSubring A → u n a ∈ R.plus)
    (hu : ∀ n a, u (n + 1) (f a) = u n a) (hd : Dense (⋃ i, Set.range (u i)))
    (E : spa R.plus ≃ₜ Isometric.compatible f)
    (hE : ∀ x i, ((E x).val i).val = ValuationSpectrum.comap (u i) x.val)
    (hl : LocallyApproximable S hs Q hQ P v hc hp) :
    ∃ φ : presentationLimitPreAdicSpace Q S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶
      presentationLimitPreAdicSpace W R.plus R.isRingOfIntegralElements.isPowerBounded_of_mem hW,
      PreAdicSpace.IsOpenImmersion φ ∧ (∀ y, E (φ.base y) = e y) ∧
      ∀ i a, presentationLimitAppTop W R.plus R.isRingOfIntegralElements.isPowerBounded_of_mem hW
        φ (u i a) = (presentationLimitPreAdicSpaceTopIso Q S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hQ).inv.val (v i a) := by
  have : IsUniform C := IsStablyUniform.isUniform
  have hi (i : ℕ) (a : A) (ha : u i a ∈ R.plus) : v i a ∈ S.plus := by
    apply S.isRingOfIntegralElements.mem_of_forall_vle_one
    intro y hy
    obtain ⟨x, hx⟩ := E.surjective (e ⟨y, hy⟩)
    have ht := hE x i
    rw [hx, he] at ht
    rw [← map_one (v i), ← comap_vle, ht, comap_vle, map_one]
    exact ((mem_spa_iff _ _).mp x.property).2 _ ha
  obtain ⟨θ, hθ, hθp, huv⟩ := extend R S f u v hu hv (huc 0) (hc 0) hi hd
  let g := spaComapTopHom θ hθ hθp
  have hg : (g : spa S.plus → spa R.plus) = E.symm ∘ e := by
    funext y
    apply E.injective
    rw [Function.comp_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rw [hE, he, show (g y).val = ValuationSpectrum.comap θ y.val
      from spaComap_val θ hθ R.plus S.plus hθp y, ValuationSpectrum.comap_comap, huv]

  have hi' : IsOpenEmbedding g := by
    rw [hg]
    exact E.symm.isOpenEmbedding.comp ho
  let χ : Pair.Hom R S := ⟨θ, hθ, hθp⟩
  refine ⟨presentationLimitPreAdicSpacePairComap W Q hW hQ (hs.isSheaf Q hQ) χ, ?_, ?_, ?_⟩
  · rw [presentationLimitPreAdicSpacePairComap_def]
    exact chart_open_immersion R S hs W hW Q hQ θ hθ hθp P v hc hp hr u huc hup huv hi' hl
  · intro y
    rw [presentationLimitPreAdicSpacePairComap_base]
    exact (congrArg E (congrFun hg y)).trans (E.apply_symm_apply _)
  · intro i a
    rw [presentationLimitAppTop_pairComap, RingHom.comp_apply]
    exact congrArg (presentationLimitPreAdicSpaceTopIso Q S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ).inv.val (RingHom.congr_fun (huv i) a)

end ScottishTwentyFive.Eventual.Model
end
