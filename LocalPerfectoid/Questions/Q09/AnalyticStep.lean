module

public import LocalPerfectoid.Questions.Q09.AnalyticSeries

/-!
# Eliminating a regular equation

Lift a Koszul relation from the quotient, correct the residual multiples
of the eliminated equation using one additional column, and cancel the
regular factor in the remaining coordinate.
-/

@[expose] public section
noncomputable section

open Function Topology TauCeti.Huber
open scoped Classical

namespace ScottishNine.Analytic

variable {ι A B : Type} [CommRing A] [CommRing B] {d : ι → A}

section Relations

variable [Fintype ι]

private theorem sum_except (i : ι) (f : ι → A) :
    (∑ j, f j) = f i + ∑ j : {j : ι // j ≠ i}, f j := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
  congr 1
  exact Finset.sum_subtype _ (fun _ ↦ by simp) f

/-- First Koszul exactness lifts through one regular equation. -/
theorem Syzygy.step (i : ι) (π : A →+* B)
    (hs : Surjective π) (hk : RingHom.ker π = Ideal.span {d i})
    (hi : Injective (fun x ↦ d i * x))
    (ht : Syzygy (fun j : {j : ι // j ≠ i} ↦ π (d j))) : Syzygy d := by
  intro c hc
  let J := {j : ι // j ≠ i}
  have hz : π (d i) = 0 := by
    rw [← RingHom.mem_ker, hk]
    exact Ideal.subset_span (Set.mem_singleton _)
  have ht' : ∑ j : J, π (d j) * π (c j) = 0 := by
    rw [sum_except i] at hc
    simpa only [map_add, map_mul, map_sum, map_zero, hz, zero_mul, zero_add] using congrArg π hc
  obtain ⟨w, hw⟩ := ht (fun j ↦ π (c j)) ht'
  choose v hv using fun k j ↦ hs (w k j)
  have hmul (k : J) : d i ∣ c k - ∑ j : J, (v k j - v j k) * d j := by
    rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
    simp only [map_sub, map_sum, map_mul, hv, hw k]
    exact sub_eq_zero.mpr rfl
  choose t ht using hmul
  let W (k j : ι) := if hk : k ≠ i then
    if hj : j ≠ i then v ⟨k, hk⟩ ⟨j, hj⟩ else t ⟨k, hk⟩
    else 0
  let C (k : ι) := ∑ j, (W k j - W j k) * d j
  have he (k : J) : c k = C k := by
    unfold C
    rw [sum_except i]
    have hs : ∀ j : J, W k j = v k j ∧ W j k = v j k := fun j ↦ by
      simp [W, k.property, j.property]
    simp only [fun j ↦ (hs j).1, fun j ↦ (hs j).2]
    rw [show W k i = t k by simp [W, k.property], show W i k = 0 by simp [W],
      sub_zero, mul_comm (t k)]
    exact (sub_eq_iff_eq_add.mp (ht k))
  refine ⟨W, fun k ↦ ?_⟩
  by_cases h : k ≠ i
  · exact he ⟨k, h⟩
  obtain rfl := not_not.mp h
  apply hi
  have hC : ∑ k, d k * C k = 0 := alternating_zero d W
  rw [sum_except k] at hc hC
  have htail : ∑ j : {j : ι // j ≠ k}, d j * c j =
      ∑ j : {j : ι // j ≠ k}, d j * C j :=
    Finset.sum_congr rfl fun j _ ↦ congrArg (d j * ·) (he j)
  rw [htail] at hc
  exact add_right_cancel (hc.trans hC.symm)

end Relations

/-- The inverse image of the remaining ideal is the original ideal. -/
theorem comap_tail (i : ι) (π : A →+* B)
    (hs : Surjective π) (hk : RingHom.ker π = Ideal.span {d i}) :
    Ideal.comap π (Ideal.span (Set.range (fun j : {j : ι // j ≠ i} ↦ π (d j)))) =
      Ideal.span (Set.range d) := by
  let e (j : {j : ι // j ≠ i}) := d j
  change Ideal.comap π (Ideal.span (Set.range (π ∘ e))) = _
  rw [Set.range_comp, ← Ideal.map_span, Ideal.comap_map_of_surjective' π hs, hk]
  have h : Set.range e ∪ {d i} = Set.range d := by
    ext x
    constructor
    · rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨j, rfl⟩
      · exact ⟨i, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inr (congrArg d hj)
      · exact Or.inl ⟨⟨j, hj⟩, rfl⟩
  rw [← Ideal.span_union, h]

section Topology

variable [TopologicalSpace A] [IsTopologicalRing A]
    [TopologicalSpace B] [IsTopologicalRing B]

/-- Closedness and uniformity of the quotient transfer through elimination
of a single equation. This does not require regularity. -/
theorem quotient_step (i : ι) (π : A →+* B)
    (ho : IsOpenQuotientMap π) (hk : RingHom.ker π = Ideal.span {d i})
    (hc : IsClosed (Ideal.span (Set.range (fun j : {j : ι // j ≠ i} ↦ π (d j))) : Set B))
    (hu : IsUniform (relQuot (fun j : {j : ι // j ≠ i} ↦ π (d j)))) :
    IsClosed (Ideal.span (Set.range d) : Set A) ∧ IsUniform (relQuot d) := by
  let e (j : {j : ι // j ≠ i}) := π (d j)
  let F := (relMk e).comp π
  have hF : IsOpenQuotientMap F :=
    (QuotientRing.isOpenQuotientMap_mk (Ideal.span (Set.range e))).comp ho
  have hk' : F.ker = Ideal.span (Set.range d) := by
    rw [← comap_tail i π ho.surjective hk]
    exact Ideal.ext fun x ↦
      (RingHom.mem_ker (f := F)).trans (Ideal.Quotient.eq_zero_iff_mem (a := π x))
  refine ⟨?_, ?_⟩
  · rw [← comap_tail i π ho.surjective hk]
    exact hc.preimage ho.continuous
  · unfold relQuot
    rw [← hk']
    let E := RingHom.quotientKerEquivOfSurjective hF.surjective
    have hm := QuotientRing.isOpenQuotientMap_mk F.ker
    have hE : Continuous E := hm.isQuotientMap.continuous_iff.mpr hF.continuous
    have hE' : IsOpenMap E := IsOpenMap.of_comp hm.continuous hm.surjective hF.isOpenMap
    exact (isUniform_iff_of_ringEquiv E hE (E.toEquiv.continuous_symm_iff.mpr hE')).mpr hu

end Topology

/-- Reindexing an arbitrary finite list of equations. -/
theorem Syzygy.reindex {κ : Type} [Fintype ι] [Fintype κ] {e : κ → A}
    (h : Syzygy e) (σ : κ ≃ ι) (hσ : ∀ k, d (σ k) = e k) : Syzygy d := by
  intro c hc
  have h' : ∑ k, e k * c (σ k) = 0 := by
    simpa only [hσ] using (σ.sum_comp (fun i ↦ d i * c i)).trans hc
  obtain ⟨w, hw⟩ := h (fun k ↦ c (σ k)) h'
  refine ⟨fun i j ↦ w (σ.symm i) (σ.symm j), fun i ↦ ?_⟩
  obtain ⟨k, rfl⟩ := σ.surjective i
  rw [← σ.sum_comp (fun j ↦ (w (σ.symm (σ k)) (σ.symm j) -
    w (σ.symm j) (σ.symm (σ k))) * d j)]
  simpa only [hσ, Equiv.symm_apply_apply] using hw k

/-- Version of the quotient step where the projected equations are
presented on another index type, for example `Fin n`. -/
theorem quotient_step_reindex [TopologicalSpace A] [IsTopologicalRing A]
    [TopologicalSpace B] [IsTopologicalRing B] (i : ι) (π : A →+* B)
    (ho : IsOpenQuotientMap π) (hk : RingHom.ker π = Ideal.span {d i})
    {κ : Type} {e : κ → B} (σ : κ ≃ {j : ι // j ≠ i}) (hσ : ∀ k, π (d (σ k)) = e k)
    (hc : IsClosed (Ideal.span (Set.range e) : Set B)) (hu : IsUniform (relQuot e)) :
    IsClosed (Ideal.span (Set.range d) : Set A) ∧ IsUniform (relQuot d) := by
  have hr : Set.range (fun j : {j : ι // j ≠ i} ↦ π (d j)) = Set.range e := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨k, rfl⟩ := σ.surjective j
      exact ⟨k, (hσ k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨σ k, hσ k⟩
  apply quotient_step i π ho hk
  · rwa [hr]
  · unfold relQuot
    rwa [hr]

end ScottishNine.Analytic

end
