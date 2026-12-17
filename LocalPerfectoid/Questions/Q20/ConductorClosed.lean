module
public import LocalPerfectoid.Questions.Q20.ConductorBound
public import LocalPerfectoid.Questions.Q20.ConductorRadical

/-! # Closedness of the radical conductor in a uniform Tate ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Filter Topology Function TauCeti TauCeti.Huber Shell ZeroAtInftyContinuousMap
open scoped ZeroAtInfty ENNReal
set_option linter.unusedSectionVars false

variable {B E : Type} [NormedCommRing B] [NormedCommRing E] (f : B →+* E)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (π : Bˣ)
    (hb : ∀ b : B, ‖(π : B) * b‖ = c * ‖b‖)
    (he : ∀ z : E, ‖f π * z‖ = c * ‖z‖)

include hc hb he in
lemma lift_bound (hi : Injective f) (h₁ : ‖(1 : E)‖ ≤ 1)
    {N : ℕ} (hN : ∀ x : E, x ∈ conductorIdeal f → ‖x‖ ≤ 1 → Cost f c N x)
    {b : B} (hb' : f b ∈ conductorIdeal f) (k : ℕ)
    (hk : ‖f b‖ ≤ c ^ (k + N)) : ‖b‖ ≤ c ^ k := by
  obtain ⟨z, hz, hz'⟩ := unscale f hc π he _ hk
  have hm : z ∈ conductorIdeal f := by
    have hπ := (π.isUnit.map f).pow (k + N)
    rw [← hz] at hb'
    change (hπ.unit : E) * z ∈ conductorIdeal f at hb'
    simpa only [Units.inv_mul_cancel_left] using
      (conductorIdeal f).mul_mem_left (↑hπ.unit⁻¹ : E) hb'
  obtain ⟨a, ha, ha'⟩ := hN z hm hz' 1 h₁
  have eq : b = (π : B) ^ (k + N) * a := hi (by rw [map_mul, map_pow, ha, mul_one, hz])
  rw [eq, mul_bound_pow π hb, pow_add, mul_assoc]
  exact mul_le_of_le_one_right (pow_pos hc k).le ha'

variable [CompleteSpace B] [CompleteSpace E] [IsTateRing B] [IsUltrametricDist E]

include hc hc' hb he in
theorem closed_of_norms (hf : Continuous f) (hi : Injective f) (h₁ : ‖(1 : E)‖ ≤ 1)
    (h : ∀ x : E, (∀ y, x ^ 2 * y ∈ Set.range f) → ∀ y, x * y ∈ Set.range f) :
    IsClosed (conductorIdeal f : Set E) := by
  obtain ⟨N, hN⟩ := conductor_bound f hc hc' π hb he hf hi h
  refine IsSeqClosed.isClosed ?_
  intro u x hu hx z
  choose b hb' using (fun n ↦ show u n * z ∈ Set.range f from (hu n) z)
  have hv : Tendsto (fun n ↦ f (b n)) atTop (𝓝 (x * z)) := by
    simp_rw [hb']
    exact hx.mul tendsto_const_nhds
  have hC : CauchySeq b := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hc'
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq _ (pow_pos hc (k + N))
    refine ⟨M, fun i hi' j hj' ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lift_bound f hc π hb he hi h₁ (N := N) hN ?_ k ?_) hk
    · rw [map_sub, hb', hb']
      exact sub_mem ((conductorIdeal f).mul_mem_right z (hu i))
        ((conductorIdeal f).mul_mem_right z (hu j))
    · rw [map_sub, ← dist_eq_norm]
      exact (hM i hi' j hj').le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨y, tendsto_nhds_unique ((hf.tendsto _).comp hy) hv⟩

section
variable {R S : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [IsTateRing S] [CompleteSpace S] [T2Space S] [IsUniform S]

/-- A radical conductor is closed even if the continuous inclusion
of complete Tate rings is not known to be a topological embedding. -/
theorem conductor_closed (g : R →+* S) (hg : Continuous g) (hi : Injective g)
    (h : ∀ x : S, (∀ y, x ^ 2 * y ∈ Set.range g) → ∀ y, x * y ∈ Set.range g) :
    IsClosed (conductorIdeal g : Set S) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (TateNormDatum R))
  have hp : IsPseudoUniformizer (g d.pseudoUniformizer) :=
    (isPseudoUniformizer_iff.mpr ⟨d.pseudoUniformizer.isUnit,
      d.isTopologicallyNilpotent_pseudoUniformizer⟩).map hg
  let := tateNormedCommRing d
  let := normalized hp d.radius_pos d.radius_lt_one
  have := normalized_ultra hp d.radius_pos d.radius_lt_one
  exact closed_of_norms g d.radius_pos d.radius_lt_one d.pseudoUniformizer
    (by simpa only [norm_tateNormedCommRing] using tateNorm_pseudoUniformizer_mul d)
      (normalized_mul hp d.radius_pos d.radius_lt_one)
    hg hi (normalized_one hp d.radius_pos d.radius_lt_one) h
end

end ScottishTwenty.Ordinary
end
