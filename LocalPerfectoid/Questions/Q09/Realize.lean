module

public import TauCeti.RingTheory.Huber.Henselian.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
public import LocalPerfectoid.Questions.Q09.Neighbourhood
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Basic

/-! # Realization of the local graph conditions from adic points -/

@[expose] public section
noncomputable section

namespace ScottishNine.Branch

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

variable {A D E : Type*} [CommRing A] [CommRing D] [CommRing E]
  [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

section Pull
variable [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]
  [TopologicalSpace E] [IsTopologicalRing E] [IsTateRing E] {σ : A →+* D} {τ : D →+* E}

theorem map_powerBounded (hσ : Continuous σ) :
    ∀ a ∈ powerBoundedSubring A, σ a ∈ powerBoundedSubring D :=
  fun _ ha ↦ mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp ha).map_of_isTateRing hσ.continuousAt)

/-- The pullback on spectra with the full power-bounded plus rings. -/
def pull (hσ : Continuous σ) : spa (powerBoundedSubring D) → spa (powerBoundedSubring A) :=
  fun y ↦ ⟨comap σ y.val, comap_mem_spa hσ (map_powerBounded hσ) y.property⟩

@[simp] theorem pull_val (hσ : Continuous σ) (y : spa (powerBoundedSubring D)) :
    (pull hσ y).val = comap σ y.val := rfl

theorem continuous_pull (hσ : Continuous σ) : Continuous (pull hσ) := by
  rw [continuous_induced_rng]
  exact (continuous_comap σ).comp continuous_subtypeVal

theorem pull_comp (hσ : Continuous σ) (hτ : Continuous τ) (z : spa (powerBoundedSubring E)) :
    pull (σ := τ.comp σ) (hτ.comp hσ) z = pull hσ (pull hτ z) :=
  Subtype.ext (congr_fun (comap_comp σ τ) z.val)

@[simp] theorem pull_id (x : spa (powerBoundedSubring A)) :
    pull (σ := RingHom.id A) continuous_id x = x :=
  Subtype.ext (congr_fun comap_id x.val)

open scoped Classical in
theorem pull_mem_iff (hσ : Continuous σ) (T : Finset A) (s : A)
    (y : spa (powerBoundedSubring D)) :
    (pull hσ y).val ∈ rationalSubset (powerBoundedSubring A) T s ↔
      y.val ∈ rationalSubset (powerBoundedSubring D) (T.image σ) (σ s) := by
    rw [← comap_preimage_rationalSubset_inter_spa σ hσ (map_powerBounded hσ) T s]
    exact ⟨fun h ↦ ⟨h, y.property⟩, fun h ↦ h.1⟩

/-- Inclusion in a rational domain persists under composition. -/
theorem comap_mem_comp (hτ : Continuous τ) {T : Finset A} {s : A}
    (h : ∀ y : spa (powerBoundedSubring D),
      comap σ y.val ∈ rationalSubset (powerBoundedSubring A) T s)
    (z : spa (powerBoundedSubring E)) :
    comap (τ.comp σ) z.val ∈ rationalSubset (powerBoundedSubring A) T s := by
  rw [comap_comp]
  exact h (pull hτ z)

theorem comap_mem_of_bounds (hσ : Continuous σ) {T : Finset A} {s : A}
    (hs : IsUnit (σ s)) (hb : ∀ t ∈ T, IsPowerBounded (σ t * (↑hs.unit⁻¹ : D)))
    (y : spa (powerBoundedSubring D)) :
    comap σ y.val ∈ rationalSubset (powerBoundedSubring A) T s :=
  comap_mem_rationalSubset hσ (map_powerBounded hσ) T s hs.mul_val_inv
    (fun t ht ↦ mem_powerBoundedSubring.mpr (hb t ht)) y.property

end Pull

section Bounds

variable [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
  [CompleteSpace D] [T0Space D] {σ : A →+* D} {T : Finset A} {s : A}

/-- The target is complete Hausdorff but need not be uniform. Pointwise
containment both inverts the denominator and bounds the actual fractions. -/
theorem realize (h : ∀ y : spa (powerBoundedSubring D),
    comap σ y.val ∈ rationalSubset (powerBoundedSubring A) T s) :
    ∃ hs : IsUnit (σ s), ∀ t ∈ T, IsPowerBounded (σ t * (↑hs.unit⁻¹ : D)) := by
  have hD := isRingOfIntegralElements_powerBoundedSubring D
  have hs : IsUnit (σ s) := isUnit_of_forall_comap_mem_rationalSubset T hD
    (fun y hy ↦ h ⟨y, hy⟩)
  refine ⟨hs, fun t ht ↦ hD.isPowerBounded_of_mem ?_⟩
  exact hD.mem_of_forall_vle_one fun y hy ↦
    vle_one_of_comap_mem_rationalSubset hs (h ⟨y, hy⟩) ht

theorem realize_iff (hσ : Continuous σ) :
    (∀ y : spa (powerBoundedSubring D),
      comap σ y.val ∈ rationalSubset (powerBoundedSubring A) T s) ↔
    ∃ hs : IsUnit (σ s), ∀ t ∈ T, IsPowerBounded (σ t * (↑hs.unit⁻¹ : D)) :=
  ⟨realize, fun ⟨hs, hb⟩ ↦ comap_mem_of_bounds hσ hs hb⟩

end Bounds

section Inequalities

variable [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] {σ : A →+* D}

/-- A power-bounded solution gives the corresponding comparison of values,
including points at which the denominator vanishes. -/
theorem pull_le (hσ : Continuous σ) {a b : A}
    (h : ∃ z : D, IsPowerBounded z ∧ σ a = σ b * z)
    (y : spa (powerBoundedSubring D)) :
    (pull hσ y).val.valuation a ≤ (pull hσ y).val.valuation b := by
  obtain ⟨z, hz, he⟩ := h
  apply (valuation_le_iff _ _ _).mpr
  rw [pull_val, comap_vle, he, mul_comm]
  have hz' := ((mem_spa_iff _ _).mp y.property).2 z (mem_powerBoundedSubring.mpr hz)
  simpa only [one_mul] using y.val.toValuativeRel.mul_vle_mul_left hz' (σ b)

end Inequalities
end ScottishNine.Branch
end
