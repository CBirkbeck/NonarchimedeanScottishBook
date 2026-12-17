module
public import LocalPerfectoid.Questions.Q18.TraceModulus

/-! # The intrinsic tower test without a characteristic assumption -/

@[expose] public section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
noncomputable section
section Transport

variable {C D : Type} [CommRing C] [CommRing D]

theorem HasTrace.transport (p : ℕ) {R : Subring C} {S : Subring D}
    (f : C ≃+* D) (hr : ∀ x ∈ R, f x ∈ S) {π a : C} (h : HasTrace p R π a) :
    HasTrace p S (f π) (f a) := by
  obtain ⟨x, hx, ht⟩ := h
  let g : R →+* S := (f.toRingHom.comp R.subtype).codRestrict S fun x ↦ hr x x.property
  let e : testRing p π a ≃+* testRing p (f π) (f a) :=
    AdjoinRoot.mapRingEquiv f _ _ (.of_eq (by simp [testPoly]))
  have he : (algebraMap D (testRing p (f π) (f a))).comp f.toRingHom =
      e.toRingHom.comp (algebraMap C (testRing p π a)) := by
    ext r
    exact (AdjoinRoot.map_of f.toRingHom (testPoly p π a) _ (by simp [testPoly]) r).symm
  refine ⟨e x, IsIntegral.map_of_comp_eq g e.toRingHom ?_ hx, ?_⟩
  · ext r
    exact DFunLike.congr_fun he (r : C)
  · rw [Algebra.trace_eq_of_equiv_equiv f e he] at ht
    exact (f.symm_apply_eq.mp ht)

theorem HasTrace.iff_of_equiv (p : ℕ) (R : Subring C) (S : Subring D)
    (f : C ≃+* D) (hr : ∀ x, f x ∈ S ↔ x ∈ R) {π a : C} :
    HasTrace p S (f π) (f a) ↔ HasTrace p R π a := by
  constructor
  · intro h
    have hi : ∀ y ∈ S, f.symm y ∈ R := fun y hy ↦ (hr _).mp (by simpa)
    simpa using HasTrace.transport p f.symm hi h
  · exact HasTrace.transport p f fun x ↦ (hr x).mpr

variable [TopologicalSpace C] [IsTopologicalRing C] [IsTateRing C]
    [UniformSpace D] [IsTopologicalRing D] [IsTateRing D]
    {f : C →+* D} (hf : IsClosedEmbedding f)

include hf in
theorem HasTrace.iff_range (p : ℕ) {π a : C} (u v : f.range)
    (hu : (u : D) = f π) (hv : (v : D) = f a) :
    HasTrace p (integers f.range) u v ↔ HasTrace p (powerBoundedSubring C) π a := by
  let e : C ≃+* f.range := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hf.injective)
  rw [show u = e π from Subtype.ext hu, show v = e a from Subtype.ext hv]
  exact HasTrace.iff_of_equiv p _ _ e (pb_embedding hf)

end Transport

section Tower
variable (p : ℕ) (A : ℕ → Type) [∀ i, CommRing (A i)]
    [∀ i, UniformSpace (A i)] [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [T2Space B] [CompleteSpace B] [IsUniform B]

/-- Intrinsic form of Problem 18 for a tower with arbitrary level types.
The embeddings identify the Hausdorff complete uniform Tate ring B with
the completion of the union, with the given topology on each level. -/
theorem perfectoid_iff_traceCriterion_any [Fact p.Prime] (ι : ∀ i, A i →+* B)
    (hι : ∀ i, IsClosedEmbedding (ι i))
    (hσ : ∀ i j h x, ι j (σ i j h x) = ι i x)
    (hd : Dense (⋃ i, Set.range (ι i))) :
    IsPerfectoidTateRing p B ↔ TraceCriterion p A σ := by
  let L : ℕ → Subring B := fun i ↦ (ι i).range
  have hL : Monotone L := by
    intro i j hij x hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨_, hσ i j hij a⟩
  have hc : ∀ i, IsClosed (L i : Set B) := fun i ↦ (hι i).isClosed_range
  rw [perfectoid_iff_traces_any p L hL hc hd]
  constructor
  · rintro ⟨n, π, h, ht⟩
    obtain ⟨t, rfl⟩ := h.1
    have h' := (small_embedding (hι n) p t).mp h
    refine ⟨n, t, h'.1, h'.2, ?_⟩
    intro i hi a ha
    obtain ⟨j, hj, u, v, hu, hv, htr⟩ := ht i hi (ι i a) ⟨_, rfl⟩
      ((pb_embedding (hι i) a).mpr ha)
    exact ⟨j, hj, (HasTrace.iff_range (hι j) p u v
      (hu.trans (hσ _ _ _ t).symm) (hv.trans (hσ _ _ _ a).symm)).mp htr⟩
  · rintro ⟨n, t, h, h', ht⟩
    refine ⟨n, ι n t, (small_embedding (hι n) p t).mpr ⟨h, h'⟩, ?_⟩
    rintro i hi _ ⟨a, rfl⟩ ha
    obtain ⟨j, hj, htr⟩ := ht i hi a ((pb_embedding (hι i) a).mp ha)
    let u : L j := ⟨_, ⟨_, hσ n j (hi.trans hj) t⟩⟩
    let v : L j := ⟨_, ⟨_, hσ i j hj a⟩⟩
    exact ⟨j, hj, u, v, rfl, rfl, (HasTrace.iff_range (hι j) p u v
      (hσ _ _ _ t).symm (hσ _ _ _ a).symm).mpr htr⟩

end Tower
end
end ScottishEighteen
