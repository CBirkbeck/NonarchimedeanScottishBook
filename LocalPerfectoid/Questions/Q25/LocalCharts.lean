module

public import LocalPerfectoid.Questions.Q25.LocalDensity

/-! # Local density from a globally dense perfectoid affinoid limit -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open ScottishTwentyOne.Tilde TopologicalSpace

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    (f : A →+* A) (p : ℕ) [Fact p.Prime]

/-- One global model supplies a chart for every path. Its dense set of global
elements pulls back from the whole open at finite stages. -/
theorem locallyDense_of_affinoid (H : AffinoidLimit f p) : LocallyDense f p := by
  obtain ⟨B, _, _, _, _, _, _, _, S, ι, hB, hs, hc, hp, ht, hd, e, he⟩ := H
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨Q, hQ⟩ := exists_pairOfDefinition_ringOfDefinition_le S.isRingOfIntegralElements.isOpen
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  refine ⟨B, _, _, _, _, _, _, _, S, hs, Q, hQ, fun _ ↦ P, ι, hc, hp, y, hB, ht, he y, ?_⟩
  apply hd.mono
  intro b hb
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hb
  have h : ⊤ ≤ (Opens.map (spaComapTopHom (ι i) (hc i) (hp i))).obj ⊤ := by
    intro _ _
    trivial
  exact ⟨i, ⊤, h, scalar P ⊤ a, pull_scalar S hs Q hQ P (ι i) (hc i) (hp i) h a⟩

end ScottishTwentyFive.Eventual.Local
end
