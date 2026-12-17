module

public import LocalPerfectoid.Questions.Q09.AnalyticStrict

/-! # Bounded images and uniformity over analytic rings -/

@[expose] public section

open Topology Filter TauCeti.Huber
open scoped Pointwise

namespace ScottishNine.Analytic

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B]

/-- A continuous homomorphism from an analytic ring preserves bounded sets.
There is no Huber-ring assumption on the target. -/
theorem bounded_image (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    {f : A →+* B} (hf : ContinuousAt f 0) {S : Set A} (hS : IsBounded S) :
    IsBounded (f '' S) := by
  classical
  obtain ⟨T, hT, hgen⟩ := (Ideal.span_eq_top_iff_finite _).mp hA
  rw [TauCeti.Huber.isBounded_iff]
  intro U hU
  have hsum : Continuous (fun z : T → B ↦ ∑ i, z i) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply i
  have ht : (fun z : T → B ↦ ∑ i, z i) ⁻¹' U ∈ 𝓝 0 :=
    hsum.continuousAt (by simpa using hU)
  rw [nhds_pi] at ht
  obtain ⟨I, -, V, hV, hsub⟩ := Filter.mem_pi.mp ht
  have hm (i : T) : (fun z : B × B ↦ z.1 * z.2) ⁻¹' V i ∈ 𝓝 (0, 0) :=
    continuous_mul.continuousAt (by simpa using hV i)
  choose W hW Y hY hm' using fun i ↦ mem_nhds_prod_iff.mp (hm i)
  choose X hX ht' using fun i ↦ TauCeti.Huber.isBounded_iff.mp hS (f ⁻¹' Y i)
    (hf.preimage_mem_nhds (by simpa using hY i))
  have hn : ∀ᶠ n : ℕ in atTop, ∀ i : T, i.val ^ n ∈ X i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    exact (show Tendsto (fun n : ℕ ↦ i.val ^ n) atTop (𝓝 0) from hT i.property) (hX i)
  obtain ⟨n, hn⟩ := hn.exists
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp <|
    (Ideal.eq_top_iff_one _).mp (Set.image_eq_range _ _ ▸ Ideal.span_pow_eq_top _ hgen n)
  have he : ∑ i : T, c i * i.val ^ n = 1 := hc'
  have hW' : ∀ᶠ z : B in 𝓝 0, ∀ i : T, z * f (c i) ∈ W i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    exact (continuous_mul_const (f (c i))).continuousAt.eventually (by simpa using hW i)
  refine ⟨_, hW', ?_⟩
  rintro _ ⟨z, hz, _, ⟨s, hs, rfl⟩, rfl⟩
  let v (i : T) := z * f (c i) * f (i.val ^ n * s)
  have hv : ∑ i, v i = z * f s := by
    simp only [v, mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum]
    simp_rw [← mul_assoc, ← Finset.sum_mul, he, one_mul]
  change z * f s ∈ U
  rw [← hv]
  apply hsub (a := v)
  intro i _
  exact hm' i (Set.mk_mem_prod (hz i) (ht' i (Set.mul_mem_mul (hn i) hs)))

theorem powerBounded_map (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    {f : A →+* B} (hf : ContinuousAt f 0) {x : A} (hx : IsPowerBounded x) :
    IsPowerBounded (f x) := by
  apply isPowerBounded_iff.mpr
  apply (bounded_image hA hf (isPowerBounded_iff.mp hx)).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨x ^ n, ⟨n, rfl⟩, map_pow f x n⟩

/-- An analytic ring carrying the induced topology of a uniform ring is uniform. -/
theorem uniform_of_inducing [IsUniform B]
    (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (f : A →+* B) (hf : IsInducing f) : IsUniform A := by
  rw [isUniform_iff, TauCeti.Huber.isBounded_iff]
  intro U hU
  rw [hf.nhds_eq_comap, map_zero] at hU
  obtain ⟨W, hW, hw⟩ := mem_comap.mp hU
  obtain ⟨V, hV, hv⟩ :=
    TauCeti.Huber.isBounded_iff.mp (IsUniform.isBounded_setOf_isPowerBounded (A := B)) W hW
  refine ⟨f ⁻¹' V, hf.continuous.continuousAt.preimage_mem_nhds (by simpa using hV), ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  apply hw
  rw [Set.mem_preimage, map_mul]
  exact hv (Set.mul_mem_mul hx (powerBounded_map hA hf.continuous.continuousAt hy))

end ScottishNine.Analytic
