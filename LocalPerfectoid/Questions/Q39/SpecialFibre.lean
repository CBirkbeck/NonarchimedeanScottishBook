module

public import LocalPerfectoid.Questions.Q39.Projections

/-! # The projection system of the chart special fibres -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre

open CategoryTheory Filter TopologicalSpace ScottishThirtyNine.Continuity
  TauCeti.Huber TauCeti.ValuationSpectrum

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    {R : Subring B} {π : R} (hπ : IsPseudoUniformizer (π : B)) (ho : IsOpen (R : Set B))

/-- The order on the indices is reversed so a product refines both factors. -/
def projections : Projections (TopCat.of ↥(spa R)) (Model π)ᵒᵈ where
  Y i := TopCat.of (Fibre (OrderDual.ofDual i))
  p i := TopCat.ofHom ⟨_, continuous_center hπ (OrderDual.ofDual i)⟩
  t {i j} g := TopCat.ofHom
    ⟨_, transition_continuous hπ ho (show OrderDual.ofDual j ≤ OrderDual.ofDual i from g)⟩
  surj i := surjective_center hπ ho _
  factor {i j} g := by
    apply TopCat.ext
    exact transition_center hπ ho (show OrderDual.ofDual j ≤ OrderDual.ofDual i from g)
  opens W := eventually_descends hπ ho W

end ScottishThirtyNine.Charts.Center.Fibre
end
