module
public import LocalPerfectoid.Questions.Q25.PathCharts
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate

/-! # The analytic covering hypothesis in Tau Ceti's category -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Topology TopologicalSpace CategoryTheory PreAdicSpace
open Model Local

variable {X : AdicSpace.{0}}

/-- On adic spaces the chart condition is precisely analyticity. -/
theorem affine_charts_iff : HasAffineCharts X.obj ↔ X.IsAnalytic := by
  rw [AdicSpace.isAnalytic_iff]
  constructor
  · intro h x
    obtain ⟨C, _, _, _, _, _, _, _, R, hR, W, hW, w, hw, hx⟩ := h x
    let U : Opens X.obj := ⟨Set.range w.base, w.isOpenEmbedding.isOpen_range⟩
    refine ⟨U, (mem_propOpens_iff _).mpr ((isTateAffinoid_iff _).mpr ?_), hx⟩
    exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, R, W, hW,
      ⟨(IsOpenImmersion.isoRestrictOfRangeEq w (O := U) rfl).symm⟩⟩
  · intro h x
    obtain ⟨U, hU, hx⟩ := h x
    obtain ⟨C, _, _, _, _, _, _, _, R, W, hW, ⟨e⟩⟩ := (isTateAffinoid_iff _).mp
      ((mem_propOpens_iff _).mp hU)
    let w := e.inv ≫ X.obj.ofRestrict U.isOpenEmbedding
    have hs : isSheafy (aff R W hW) := isSheafy_of_isOpenImmersion X.property.isSheafy w
    have hR : IsSheafyForEveryPresentation R.plus :=
      (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf W).mpr
        ⟨R.isRingOfIntegralElements, (isSheafy_presentationLimitPreAdicSpace_iff W _ _ hW).mp hs⟩
    let y : X.obj.restrict U.isOpenEmbedding := ⟨x, hx⟩
    exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, R, hR, W, hW, w, inferInstance, e.hom.base y,
      congrArg (fun f ↦ (X.obj.ofRestrict U.isOpenEmbedding).base (f.base y)) e.hom_inv_id⟩

end ScottishTwentyFive.Eventual.Rigid
end
