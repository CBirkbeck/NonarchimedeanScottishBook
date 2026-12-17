module
public import LocalPerfectoid.Questions.Q20.ClosePurity
public import TauCeti.RingTheory.Huber.OpenIdeal

/-! # Continuous maps to a possibly non-separated localization -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber Function Topology Filter
open scoped Pointwise

variable {D X : Type} [CommRing D] [CommRing X] [TopologicalSpace X] [IsTopologicalRing X]
  [Algebra D X] {δ : D} [IsLocalization.Away δ X]
  (hX : (𝓝 (0 : X)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (awayNhd δ X n : Set X)))

include hX in
theorem pb_to_closure {x : X} (hx : IsPowerBounded x) : x ∈ awayCompleteIntegralClosure δ X := by
  have hδ := isPseudoUniformizer_algebraMap_of_hasBasis hX
  have hD := isOpen_range_algebraMap_of_hasBasis hX
  obtain ⟨n, hn⟩ := (isPowerBounded_iff.mp hx).exists_pow_mul_subset hδ.isTopologicallyNilpotent
    (hD.mem_nhds (zero_mem _))
  rw [mem_awayCompleteIntegralClosure]
  refine ⟨n, fun m ↦ ?_⟩
  rw [Algebra.smul_def, map_pow]
  exact hn ⟨_, Set.mem_singleton _, _, ⟨m, rfl⟩, rfl⟩

include hX in
theorem continuous_extension {T E : Type} [CommRing T] [CommRing E] [Algebra T E]
    [TopologicalSpace E] [IsTopologicalRing E] {π : T} [IsLocalization.Away π E]
    (hT : IsOpen ((algebraMap T E).range : Set E)) (i : T →+* D) (hi : i π = δ) :
    ∃ j : E →+* X, Continuous j ∧ ∀ t, j (algebraMap T E t) = algebraMap D X (i t) := by
  have hu : IsUnit (((algebraMap D X).comp i) π) := by
    rw [RingHom.comp_apply, hi]
    exact IsLocalization.Away.algebraMap_isUnit _
  let j := IsLocalization.Away.lift (S := E) π hu
  have hj (t : T) : j (algebraMap T E t) = algebraMap D X (i t) :=
    IsLocalization.Away.lift_eq π hu t
  refine ⟨j, continuous_of_continuousAt_zero _ ?_, hj⟩
  rw [ContinuousAt, map_zero]
  apply hX.tendsto_right_iff.mpr
  intro n _
  let u := ((IsLocalization.Away.algebraMap_isUnit (S := E) π).pow n).unit
  have ho : IsOpen ((fun x : E ↦ ↑u⁻¹ * x) ⁻¹' ((algebraMap T E).range : Set E)) :=
    hT.preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp; exact ⟨_, map_zero _⟩)] with x hx
  obtain ⟨a, ha⟩ := (show ↑u⁻¹ * x ∈ (algebraMap T E).range from hx)
  have he : algebraMap T E (π ^ n * a) = x := by
    rw [map_mul, map_pow, ha]
    exact u.mul_inv_cancel_left _
  rw [← he, hj, map_mul, map_pow, hi]
  exact algebraMap_pow_mul_mem_awayNhd _ _

theorem pb_reflect {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A]
    [TopologicalSpace B] {f : A →+* B} (hf : IsInducing f)
    {x : A} (hx : IsPowerBounded (f x)) : IsPowerBounded x := by
  rw [isPowerBounded_iff, Huber.isBounded_iff] at hx ⊢
  intro U hU
  rw [hf.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨W, hW, hWV⟩ := hx V hV
  refine ⟨f ⁻¹' W, ?_, ?_⟩
  · rw [hf.nhds_eq_comap, map_zero]
    exact Filter.preimage_mem_comap hW
  · rintro _ ⟨a, ha, _, ⟨n, rfl⟩, rfl⟩
    apply hVU
    rw [Set.mem_preimage, map_mul, map_pow]
    exact hWV ⟨_, ha, _, ⟨n, rfl⟩, rfl⟩

end ScottishTwenty.Purity
end
