module

public import LocalPerfectoid.Questions.Q16.YonedaCover

/-! # A categorical quotient with no representable atlas for the sheaf quotient

The universal invariant map for all targets with representable atlas
relation is induced by the adic projection to the original Stone chart.
The ambient sheaf quotient of the same action admits no such atlas.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Site Set ScottishSixteen.Twisted ScottishSixteen.ProfiniteChart

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (σ : actionSpace F p omitted ⟶ actionSpace F p omitted)
    (hl : sheet F p omitted false ≫ σ = sheet F p omitted true)
    (hr : sheet F p omitted true ≫ σ = sheet F p omitted false)

theorem omitted_agreement {Y : Sheaf (vTopology p) (Type 1)}
    (M : Atlas Y) (a b : vRep p (profinite p F K) ⟶ Y)
    (h : omitted ⊆ agrees p F a b) : a = b := by
  have he := Atlas.geometric p M F a b (fun _ hS ↦ h (omitted_ideal.fin hS))
  have hfull := strict_separation.2.2.2 _ h (he.realized (h (omitted_ideal.fin finite_empty)))
  have htop : vMap p (inc p F univ) ≫ a = vMap p (inc p F univ) ≫ b :=
    hfull (mem_univ univ)
  obtain ⟨k, hk⟩ := probe_factor p F (𝟙 (profinite p F K)) (A := univ)
    (fun _ _ _ ↦ mem_univ _)
  have h' := congrArg (vMap p k ≫ ·) htop
  unfold vMap at h'
  rwa [section_comp_assoc, section_comp_assoc, hk, section_id, Category.id_comp,
    Category.id_comp] at h'

include hl hr in
theorem projection_universal :
    UniversalQuotient (fun Y ↦ Nonempty (Atlas Y)) ((space p).map σ)
      ((space p).map (project F p omitted)) := by
  have po := action_pushout p F omitted
  have he : σ ≫ project F p omitted = project F p omitted := by
    apply (OpenGlue.po (j F p omitted) (k F p omitted)).hom_ext
    · rw [← Category.assoc, hl, sheet_project, sheet_project]
    · rw [← Category.assoc, hr, sheet_project, sheet_project]
  refine ⟨by rw [← (space p).map_comp, he], ?_⟩
  rintro Y ⟨M⟩ f hf
  let u := (space p).map (sheet F p omitted false) ≫ f
  have h' : (space p).map (sheet F p omitted true) ≫ f = u := by
    rw [← hl, (space p).map_comp, Category.assoc, hf]
  have hc : (space p).map (j F p omitted) ≫ u = (space p).map (k F p omitted) ≫ u := by
    unfold u
    rw [← Category.assoc, po.w, Category.assoc, h']
  have hab := omitted_agreement p F M _ _ ((overlap_agreement p F omitted omitted_ideal u).mp hc)
  let g := fromLeft p F u
  have hg : (space p).map (ProfiniteChart.map F p Twisted.coord) ≫ g = u := by
    apply double_ext p F
    · change (space p).map (ProfiniteChart.map F p left) ≫ _ = _
      erw [← Category.assoc, ← (space p).map_comp, ← map_comp,
        show Twisted.coord.comp left = ContinuousMap.id K from ContinuousMap.ext coord_left,
        map_id, (space p).map_id, Category.id_comp]
    · change (space p).map (ProfiniteChart.map F p right) ≫ _ = _
      erw [← Category.assoc, ← (space p).map_comp, ← map_comp,
        show Twisted.coord.comp right = ContinuousMap.id K from ContinuousMap.ext coord_right,
        map_id, (space p).map_id, Category.id_comp]
      exact hab
  refine ⟨g, ?_, ?_⟩
  · apply po.hom_ext
    · erw [← Category.assoc, ← (space p).map_comp, sheet_project, hg]
    · erw [← Category.assoc, ← (space p).map_comp, sheet_project, hg, h']
  · intro w hw
    have h' := congrArg ((space p).map (probeMap F p omitted) ≫ ·) hw
    rw [← Category.assoc, ← (space p).map_comp, probe_project, (space p).map_id,
      Category.id_comp, probeMap, (space p).map_comp, Category.assoc] at h'
    exact h'

end ScottishSixteen.Support.Perf
end
