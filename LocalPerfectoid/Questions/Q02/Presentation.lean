module

public import LocalPerfectoid.Questions.Q02.OpenLifts
public import LocalPerfectoid.Questions.Q02.SpectralModel
public import LocalPerfectoid.Questions.Q02.LaurentRecovery

/-!
# An exact presentation by perfectoid Tate rings

Only the three local terms need to be perfectoid. The global topology
enters through continuity and the complete Tate hypotheses. No strictness
of the given exact square is required.
-/

@[expose] public section
namespace ScottishBook.Question02.Graph

open TauCeti.Huber TauCeti.Perfectoid Filter Topology TopologicalSpace
open scoped Uniformity

inductive Presented (p : ℕ) (A : Type) [CommRing A] [TopologicalSpace A] : Prop where
  | intro {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
      [UniformSpace B] [UniformSpace C] [UniformSpace D]
      [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
      [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
      [IsTateRing B] [IsTateRing C] [IsTateRing D]
      [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
      [T2Space B] [T2Space C] [T2Space D]
      [IsPerfectoidTateRing p B] [IsPerfectoidTateRing p C] [IsPerfectoidTateRing p D]
      (S : Square A B C D) (e : S.Exact) (hl : Continuous S.l) (hr : Continuous S.r)
      (hf : Continuous S.f) (hg : Continuous S.g) : Presented p A

namespace Presented
variable {p : ℕ} {A : Type} [CommRing A]

theorem of_equiv [TopologicalSpace A] {X : Type} [CommRing X] [TopologicalSpace X]
    (H : Presented p A) (e : X ≃+* A) (he : Continuous e) : Presented p X := by
  obtain ⟨S, h, hl, hr, hf, hg⟩ := H
  let U : Square X _ _ _ :=
    ⟨S.l.comp e.toRingHom, S.r.comp e.toRingHom, S.f, S.g, fun x ↦ S.comm (e x)⟩
  refine ⟨U, ?_, hl.comp he, hr.comp he, hf, hg⟩
  refine ⟨fun x hx hy ↦ e.injective ((h.separated (e x) hx hy).trans (map_zero e).symm),
    ?_, h.split⟩
  intro b c hbc
  obtain ⟨a, ha, ha'⟩ := h.glue b c hbc
  exact ⟨e.symm a, by change S.l (e (e.symm a)) = b; rwa [e.apply_symm_apply],
    by change S.r (e (e.symm a)) = c; rwa [e.apply_symm_apply]⟩

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A]

omit [T2Space A] in
theorem uniform (H : Presented p A) : IsUniform A := by
  obtain ⟨S, h, hl, hr, hf, hg⟩ := H
  rename_i B C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : (𝓤 A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : (𝓤 B).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : (𝓤 C).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : IsUniform B := IsPerfectoidTateRing.isUniform p
  have : IsUniform C := IsPerfectoidTateRing.isUniform p
  exact h.uniform hl hr hf hg

end Presented
end ScottishBook.Question02.Graph
end
