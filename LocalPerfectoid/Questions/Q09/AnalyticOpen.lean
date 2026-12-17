module

public import TauCeti.RingTheory.Huber.OpenMapping
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# Open mapping over analytic rings

Powers of a fixed finite family of topologically nilpotent generators
of the unit ideal give simultaneous dilations in the Baire argument.
The size of the family is independent of the exponent, so the source
need not have a basis of additive subgroups.
-/

@[expose] public section

open Function Filter Topology TauCeti
open scoped Pointwise

namespace ScottishNine.Analytic

variable {A M N : Type*} [CommRing A] [TopologicalSpace A]
    [AddCommGroup M] [Module A M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [Module A N] [ContinuousConstSMul A N]

section Baire

variable [TopologicalSpace M] [IsTopologicalAddGroup M]

omit [TopologicalSpace A] [ContinuousConstSMul A N] in
/-- Neighbourhoods small enough that adding independently approximable
points in their images produces an approximable point in the large image. -/
private theorem sum_neighbourhoods (ι : Type*) [Fintype ι] (f : M →ₗ[A] N)
    {U : Set M} (hU : U ∈ 𝓝 (0 : M)) :
    ∃ V : ι → Set M, (∀ i, V i ∈ 𝓝 0) ∧
      ∀ z : ι → N, (∀ i, z i ∈ closure (f '' V i)) →
        (∑ i, z i) ∈ closure (f '' U) := by
  have hsum : Continuous (fun z : ι → M ↦ ∑ i, z i) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply i
  have ht : (fun z : ι → M ↦ ∑ i, z i) ⁻¹' U ∈ 𝓝 0 :=
    hsum.continuousAt (by simpa using hU)
  rw [nhds_pi] at ht
  obtain ⟨I, -, V, hV, hsub⟩ := Filter.mem_pi.mp ht
  refine ⟨V, hV, fun z hz ↦ ?_⟩
  have hz' : z ∈ closure (Set.univ.pi (fun i ↦ f '' V i)) :=
    mem_closure_pi.mpr fun i _ ↦ hz i
  apply map_mem_closure (f := fun w : ι → N ↦ ∑ i, w i)
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i) hz'
  intro w hw
  choose x hx he using fun i ↦ (show ∃ x ∈ V i, f x = w i from hw i (Set.mem_univ _))
  exact ⟨∑ i, x i, hsub (a := x) (fun i _ ↦ hx i), by simp only [map_sum, he]⟩

/-- The Baire step for a simultaneous family of shrinking scalars.
Only continuity in the scalar variable at zero on the source is needed. -/
theorem closure_image_mem_nhds_zero [BaireSpace N]
    (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (f : M →ₗ[A] N) (hf : Surjective f)
    (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0)
    {U : Set M} (hU : U ∈ 𝓝 (0 : M)) : closure (f '' U) ∈ 𝓝 (0 : N) := by
  classical
  obtain ⟨T, hT, hgen⟩ := (Ideal.span_eq_top_iff_finite _).mp hA
  obtain ⟨V, hV, hadd⟩ := sum_neighbourhoods T f hU
  choose W hW _ hneg hsub using fun i ↦ exists_closed_nhds_zero_neg_eq_add_subset (hV i)
  let H (n : ℕ) : Set N := ⋂ i : T, (fun y : N ↦ (i.val ^ n) • y) ⁻¹' closure (f '' W i)
  have hclosed (n) : IsClosed (H n) := isClosed_iInter fun i ↦
    isClosed_closure.preimage (continuous_id.const_smul (i.val ^ n))
  have hcov : ⋃ n, H n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := hf y
    have hev : ∀ᶠ n : ℕ in atTop, ∀ i : T, (i.val ^ n) • x ∈ W i := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      have hn : Tendsto (fun n : ℕ ↦ i.val ^ n) atTop (𝓝 0) := hT i.property
      exact ((hc x).tendsto.comp hn).eventually (by simpa using hW i)
    obtain ⟨n, hn⟩ := hev.exists
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iInter.mpr fun i ↦ ?_⟩
    exact subset_closure ⟨_, hn i, map_smul f _ _⟩
  obtain ⟨n, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcov
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp <|
    (Ideal.eq_top_iff_one _).mp (Set.image_eq_range _ _ ▸ Ideal.span_pow_eq_top _ hgen n)
  have he : ∑ i : T, c i * i.val ^ n = 1 := hc'
  have he' : ∀ᶠ z : N in 𝓝 0, ∀ i : T, c i • z + y ∈ H n := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hh : Continuous (fun z : N ↦ c i • z + y) :=
      (continuous_id.const_smul _).add continuous_const
    exact hh.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.mp hy)
  refine Filter.mem_of_superset he' fun z hz ↦ ?_
  let u (i : T) := i.val ^ n • (c i • z)
  have hu : ∑ i, u i = z := by
    simp only [u, smul_smul, mul_comm _ (c _), ← Finset.sum_smul, he, one_smul]
  rw [← hu]
  apply hadd
  intro i
  have ht : u i ∈ closure (f '' W i) - closure (f '' W i) :=
    ⟨_, Set.mem_iInter.mp (hz i) i, _, Set.mem_iInter.mp (interior_subset hy) i,
      by simp [u, smul_add]⟩
  apply closure_mono _ (closure_sub_closure_subset _ _ ht)
  rw [← Set.image_sub]
  apply Set.image_mono
  rw [sub_eq_add_neg, hneg]
  exact hsub i

end Baire

variable [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
    [(𝓝 (0 : M)).IsCountablyGenerated] [ContinuousSMul A M]

/-- The open mapping theorem for analytic scalar rings. -/
theorem isOpenMap [T0Space N] [BaireSpace N]
    (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (f : M →ₗ[A] N) (hf : Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) : IsOpenMap (f : M → N) :=
  isOpenMap_of_closure_image_mem_nhds f hfc fun _ hU ↦
    closure_image_mem_nhds_zero hA f hf
      (fun _ ↦ (continuous_id.smul continuous_const).continuousAt) hU

/-- A continuous surjection induces the quotient topology. -/
theorem isQuotientMap [T0Space N] [BaireSpace N]
    (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (f : M →ₗ[A] N) (hf : Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) : IsQuotientMap (f : M → N) :=
  (isOpenMap hA f hf hfc).isQuotientMap (continuous_of_continuousAt_zero f hfc) hf

/-- For a closed range the subspace topology is the quotient topology. -/
theorem isStrictMap_of_isClosed_range [TopologicalSpace.IsCompletelyMetrizableSpace N]
    (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (f : M →ₗ[A] N) (hfc : ContinuousAt (f : M → N) 0)
    (hr : IsClosed (f.range : Set N)) : IsStrictMap (f : M → N) := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace f.range :=
    hr.isClosedEmbedding_subtypeVal.IsCompletelyMetrizableSpace
  have hcont : Continuous (f.rangeRestrict : M → f.range) :=
    (continuous_of_continuousAt_zero f hfc).subtype_mk _
  exact LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mpr
    ⟨f.surjective_rangeRestrict, hcont,
      isOpenMap hA f.rangeRestrict f.surjective_rangeRestrict hcont.continuousAt⟩

end ScottishNine.Analytic
