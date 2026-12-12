module
public import LocalPerfectoid.EighteenEtale
public import TauCeti.RingTheory.Huber.Normed

@[expose] public section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
noncomputable section
section Transport

variable {C D : Type} [CommRing C] [CommRing D]

private theorem HasTrace.map (p : ℕ) {R : Subring C} {S : Subring D}
    (f : C ≃+* D) (hr : ∀ x ∈ R, f x ∈ S) {π a : C} (h : HasTrace p R π a) :
    HasTrace p S (f π) (f a) := by
  obtain ⟨x,hx,ht⟩ := h
  let g : R →+* S := (f.toRingHom.comp R.subtype).codRestrict S fun x ↦ hr x x.property
  let e : testRing p π a ≃+* testRing p (f π) (f a) :=
    AdjoinRoot.mapRingEquiv f _ _ (.of_eq (by simp [testPoly]))
  have he : (algebraMap D (testRing p (f π) (f a))).comp f.toRingHom =
      e.toRingHom.comp (algebraMap C (testRing p π a)) := by
    ext r
    exact (AdjoinRoot.map_of f.toRingHom (testPoly p π a) _ (by simp [testPoly]) r).symm
  refine ⟨e x,IsIntegral.map_of_comp_eq g e.toRingHom ?_ hx,?_⟩
  · ext r
    exact DFunLike.congr_fun he (r:C)
  · rw [Algebra.trace_eq_of_equiv_equiv f e he] at ht
    exact (f.symm_apply_eq.mp ht)

private theorem hasTrace_congr (p : ℕ) (R : Subring C) (S : Subring D)
    (f : C ≃+* D) (hr : ∀ x, f x ∈ S ↔ x ∈ R) {π a : C} :
    HasTrace p S (f π) (f a) ↔ HasTrace p R π a := by
  constructor
  · intro h
    have hi : ∀ y ∈ S, f.symm y ∈ R := fun y hy ↦ (hr _).mp (by simpa)
    simpa using HasTrace.map p f.symm hi h
  · exact HasTrace.map p f fun x ↦ (hr x).mpr

variable [TopologicalSpace C] [IsTopologicalRing C] [IsTateRing C]
    [UniformSpace D] [IsTopologicalRing D] [IsTateRing D]
    {f : C →+* D} (hf : IsClosedEmbedding f)

include hf in
theorem pb_embedding (x : C) :
    f x ∈ powerBoundedSubring D ↔ x ∈ powerBoundedSubring C := by
  let e : C ≃+* f.range := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hf.injective)
  have he : Continuous e := hf.continuous.subtype_mk _
  have he' : Continuous e.symm := by
    apply hf.isInducing.continuous_iff.mpr
    convert (continuous_subtypeVal (p := fun x : D ↦ x ∈ f.range)) using 1
    exact funext fun x ↦ congrArg Subtype.val (e.apply_symm_apply x)
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := C)
  rw [mem_powerBoundedSubring,mem_powerBoundedSubring]
  change IsPowerBounded (e x : D) ↔ _
  rw [f.range.isPowerBounded_coe_iff (hw.map hf.continuous) ⟨_,rfl⟩,isPowerBounded_iff,
    isPowerBounded_iff,← isBounded_image_ringEquiv_iff e he he',← Set.range_comp]
  simp [Function.comp_def]


include hf in
private theorem trace_embedding (p : ℕ) {π a : C} (u v : f.range)
    (hu : (u:D) = f π) (hv : (v:D) = f a) :
    HasTrace p (integers f.range) u v ↔ HasTrace p (powerBoundedSubring C) π a := by
  let e : C ≃+* f.range := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hf.injective)
  rw [show u = e π from Subtype.ext hu, show v = e a from Subtype.ext hv]
  exact hasTrace_congr p _ _ e (pb_embedding hf)

include hf in
theorem small_embedding (p : ℕ) (π : C) :
    Small p f.range (f π) ↔ IsPseudoUniformizer π ∧
      ∃ u ∈ powerBoundedSubring C, (p:C) = π^(2*p+2)*u := by
  constructor
  · rintro ⟨_,ht,⟨_,⟨v,rfl⟩,hv⟩,_,⟨u,rfl⟩,hbu,hpu⟩
    refine ⟨isPseudoUniformizer_iff.mpr ⟨IsUnit.of_mul_eq_one v ?_,?_⟩,u,
      (pb_embedding hf u).mp hbu,?_⟩
    · exact hf.injective (by rw [map_mul,map_one,hv])
    · change Tendsto (fun n : ℕ ↦ π^n) atTop (𝓝 0)
      rw [hf.isInducing.tendsto_nhds_iff,map_zero]
      simp only [Function.comp_def,map_pow]
      exact ht
    · exact hf.injective (by rw [map_natCast,map_mul,map_pow,hpu])
  · rintro ⟨ht,u,hbu,hpu⟩
    let v : C := ↑ht.isUnit.unit⁻¹
    have hv : π * v = 1 := ht.isUnit.mul_val_inv
    refine ⟨⟨_,rfl⟩,(ht.map hf.continuous).isTopologicallyNilpotent,
      ⟨f v,⟨_,rfl⟩,?_⟩,f u,⟨_,rfl⟩,(pb_embedding hf u).mpr hbu,?_⟩
    · rw [← map_mul,hv,map_one]
    · rw [← map_natCast f,hpu,map_mul,map_pow]

end Transport

section Tower
variable (p : ℕ) (A : ℕ → Type) [∀ i, CommRing (A i)]
    [∀ i, UniformSpace (A i)] [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)

/-- The trace condition uses only the original finite levels and their
transition maps. Its definition does not refer to any infinite level. -/
def TraceCriterion : Prop :=
  ∃ n, ∃ π : A n, IsPseudoUniformizer π ∧
    (∃ u ∈ powerBoundedSubring (A n), (p:A n) = π^(2*p+2)*u) ∧
    ∀ i, ∀ hi : n ≤ i, ∀ a ∈ powerBoundedSubring (A i),
      ∃ j, ∃ hj : i ≤ j,
        HasTrace p (powerBoundedSubring (A j)) (σ n j (hi.trans hj) π) (σ i j hj a)


variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [T2Space B] [CompleteSpace B] [IsUniform B]

/-- Intrinsic form of Problem 18 for a tower with arbitrary level types.
The embeddings identify the Hausdorff complete uniform Tate ring B with
the completion of the union, with the given topology on each level. -/
theorem perfectoid_iff_traceCriterion [Fact p.Prime] (ι : ∀ i, A i →+* B)
    (hι : ∀ i, IsClosedEmbedding (ι i))
    (hσ : ∀ i j h x, ι j (σ i j h x) = ι i x)
    (hd : Dense (⋃ i, Set.range (ι i))) (hpB : IsUnit (p:B) ∨ (p:B) = 0) :
    IsPerfectoidTateRing p B ↔ TraceCriterion p A σ := by
  let L : ℕ → Subring B := fun i ↦ (ι i).range
  have hL : Monotone L := by
    intro i j hij x hx
    obtain ⟨a,rfl⟩ := hx
    exact ⟨_,hσ i j hij a⟩
  have hc : ∀ i, IsClosed (L i : Set B) := fun i ↦ (hι i).isClosed_range
  rw [perfectoid_iff_traces p L hL hc hd hpB]
  constructor
  · rintro ⟨n,π,h,ht⟩
    obtain ⟨t,rfl⟩ := h.1
    have h' := (small_embedding (hι n) p t).mp h
    refine ⟨n,t,h'.1,h'.2,?_⟩
    intro i hi a ha
    obtain ⟨j,hj,u,v,hu,hv,htr⟩ := ht i hi (ι i a) ⟨_,rfl⟩
      ((pb_embedding (hι i) a).mpr ha)
    exact ⟨j,hj,(trace_embedding (hι j) p u v
      (hu.trans (hσ _ _ _ t).symm) (hv.trans (hσ _ _ _ a).symm)).mp htr⟩
  · rintro ⟨n,t,h,h',ht⟩
    refine ⟨n,ι n t,(small_embedding (hι n) p t).mpr ⟨h,h'⟩,?_⟩
    rintro i hi _ ⟨a,rfl⟩ ha
    obtain ⟨j,hj,htr⟩ := ht i hi a ((pb_embedding (hι i) a).mp ha)
    let u : L j := ⟨_,⟨_,hσ n j (hi.trans hj) t⟩⟩
    let v : L j := ⟨_,⟨_,hσ i j hj a⟩⟩
    exact ⟨j,hj,u,v,rfl,rfl,(trace_embedding (hι j) p u v
      (hσ _ _ _ t).symm (hσ _ _ _ a).symm).mpr htr⟩

end Tower

/-- The isometric Banach formulation. The spectral norm need only be assumed
power-multiplicative on the finite levels. Uniformity at infinity follows
from density. Any scalar field in B suffices, including ℚₚ. -/
theorem perfectoid_iff_spectral (p : ℕ) [Fact p.Prime] (A : ℕ → Type)
    [∀ i, NormedCommRing (A i)] [∀ i, IsTateRing (A i)] [∀ i, CompleteSpace (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    (hA : ∀ i, IsPowMul (‖·‖ : A i → ℝ))
    {B : Type} [NormedCommRing B] [IsTateRing B] [CompleteSpace B]
    {K : Type} [Field K] (f : K →+* B) (ι : ∀ i, A i →+* B)
    (hι : ∀ i, Isometry (ι i)) (hσ : ∀ i j h x, ι j (σ i j h x) = ι i x)
    (hd : Dense (⋃ i, Set.range (ι i))) :
    IsPerfectoidTateRing p B ↔ TraceCriterion p A σ := by
  have hpm : IsPowMul (‖·‖ : B → ℝ) := by
    intro x n hn
    let S := {b : B | ‖b^n‖ = ‖b‖^n}
    have hc : IsClosed S :=
      isClosed_eq (continuous_id.pow n).norm (continuous_id.norm.pow n)
    apply closure_minimal _ hc (hd x)
    intro b hb
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hb
    change ‖ι i a ^ n‖ = ‖ι i a‖ ^ n
    rw [← map_pow,(hι i).norm_map_of_map_zero (map_zero _),
      (hι i).norm_map_of_map_zero (map_zero _)]
    exact hA i a hn
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  have : IsUniform B := IsUniform.of_isPowMul hw hpm
  apply perfectoid_iff_traceCriterion p A σ ι (fun i ↦ (hι i).isClosedEmbedding) hσ hd
  rw [← map_natCast f]
  by_cases h : (p:K) = 0
  · exact .inr (by rw [h,map_zero])
  · exact .inl ((isUnit_iff_ne_zero.mpr h).map f)

end
end ScottishEighteen
