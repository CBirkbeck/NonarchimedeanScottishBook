module
public import LocalPerfectoid.Questions.Q20.ShellNorm

/-! # Maps preserving the normalized spectral gauges -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber Topology Filter

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

variable {A B : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [CommRing B] [UniformSpace B] [IsTopologicalRing B]

omit [IsTopologicalRing A] [IsTopologicalRing B] in
/-- Reflection uses only the induced topology, with no completeness
assumption and no extension of scalars. -/
private lemma reflect_pb {f : A →+* B} (hf : IsInducing f) {x : A}
    (hx : IsPowerBounded (f x)) : IsPowerBounded x := by
  apply isPowerBounded_iff.mpr
  apply Huber.isBounded_iff.mpr
  intro U hU
  rw [hf.nhds_eq_comap,map_zero] at hU
  obtain ⟨V,hV,hVU⟩ := mem_comap.mp hU
  obtain ⟨W,hW,hWV⟩ := Huber.isBounded_iff.mp (isPowerBounded_iff.mp hx) _ hV
  refine ⟨f ⁻¹' W,?_,?_⟩
  · rw [hf.nhds_eq_comap,map_zero]
    exact preimage_mem_comap hW
  · rintro _ ⟨a,ha,_,⟨n,rfl⟩,rfl⟩
    apply hVU
    change f (a*x^n) ∈ V
    rw [map_mul,map_pow]
    exact hWV ⟨f a,ha,_,⟨n,rfl⟩,rfl⟩

variable [IsTateRing A] [IsUniform A] [IsTateRing B] [IsUniform B]
    {π : A} (hπ : IsPseudoUniformizer π) {τ : B} (hτ : IsPseudoUniformizer τ)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (f : A →+* B)

private lemma datum_map (hf : Continuous f) (x : A) (hx : x ∈ (normDatum hπ hc hc').ringOfDefinition) :
    f x ∈ (normDatum hτ hc hc').ringOfDefinition :=
  mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp hx).map_of_isPseudoUniformizer hπ hf.continuousAt)

include hc hc' hπ hτ in
private lemma gauge_map (hf : IsInducing f) (he : f π = τ) (x : A) :
    tateNorm (normDatum hτ hc hc') (f x) = tateNorm (normDatum hπ hc hc') x := by
  let d := normDatum hπ hc hc'
  let e := normDatum hτ hc hc'
  apply le_antisymm (tateNorm_map_le d e f (datum_map hπ hτ hc hc' f hf.continuous) he rfl x)
  have hu : Units.map (f : A →* B) d.pseudoUniformizer = e.pseudoUniformizer := Units.ext he
  have hmap (m : ℤ) :
      f ((d.pseudoUniformizer ^ m : Aˣ) : A) = ((e.pseudoUniformizer ^ m : Bˣ) : B) := by
    rw [← hu,← map_zpow,Units.coe_map,MonoidHom.coe_ofClass]
  refine le_of_forall_gt fun t ht ↦ ?_
  obtain ⟨n,hn,hnt⟩ := (tateNorm_lt_iff e).mp ht
  apply (tateNorm_lt_iff d).mpr
  refine ⟨n,?_,hnt⟩
  apply mem_powerBoundedSubring.mpr
  apply reflect_pb hf
  rw [map_mul,hmap]
  exact mem_powerBoundedSubring.mp hn

variable [T2Space A] [IsUniformAddGroup A] [T2Space B] [IsUniformAddGroup B]

/-- Every continuous map respecting the chosen units is contractive. -/
theorem normalized_le (hf : Continuous f) (he : f π = τ) :
    letI := normalized hπ hc hc'
    letI := normalized hτ hc hc'
    ∀ x, ‖f x‖ ≤ ‖x‖ :=
  spectralSeminorm_map_le (normDatum hπ hc hc') (normDatum hτ hc hc') f
    (datum_map hπ hτ hc hc' f hf) he rfl

/-- A topological embedding respecting the chosen units is isometric. -/
theorem normalized_eq (hf : IsInducing f) (he : f π = τ) :
    letI := normalized hπ hc hc'
    letI := normalized hτ hc hc'
    ∀ x, ‖f x‖ = ‖x‖ := by
  intro x
  refine tendsto_nhds_unique (tendsto_spectralSeminorm (normDatum hτ hc hc') (f x))
    ((tendsto_spectralSeminorm (normDatum hπ hc hc') x).congr ?_)
  intro n
  rw [← map_pow,gauge_map hπ hτ hc hc' f hf he]

end ScottishTwenty.Shell
end
